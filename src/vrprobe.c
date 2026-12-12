// vrprobe.dll - read-only probe for the GTA VI (Xbox build 1.0.2.1) VR work.
// Hooks the game's ffxDispatch import, passes every call through unchanged,
// and logs the camera numbers FSR receives (FOV, near, far, sizes, jitter)
// to vrprobe.log next to this DLL. Changes nothing in the game's behaviour.
#include <windows.h>
#include <initguid.h>
#include <d3d12.h>
#include <dxgi1_4.h>
#include <d3dcommon.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <tlhelp32.h>

#define EXE_STAMP  0x6af783d4u
#define RVA_PUBFRAME 0xa02cf40u
#define EXE_SIZE   0xb06d000u
#define RVA_IAT_FFXDISPATCH 0x6793fd8u

typedef int32_t (*ffxDispatch_t)(void *ctx, void *desc);
static ffxDispatch_t g_orig;
static void *volatile *g_slot;   /* v40: the game's ffxDispatch import slot: read at every call (LarpCity may fill it after we hook) */
static void *volatile g_slot_last;
static uint8_t *g_base;
void *g_rbx;                 /* the game's rbx at the call: its upscaler-params struct (FOV at +0x48) */
static FILE *g_dump;
static char g_dumppath[MAX_PATH];
int32_t hook_ffxDispatch(void *ctx, void *desc);
extern char hook_entry[];
__asm__(".text\n.globl hook_entry\nhook_entry:\n  movq %rbx, g_rbx(%rip)\n  jmp hook_ffxDispatch\n");
static FILE *g_log;
static CRITICAL_SECTION g_cs;
static char g_logpath[MAX_PATH];
static char g_sz_msg[200];   /* v49: what the picture-size step did at load (set in DllMain) */

static void logf_(const char *fmt, ...) {
    EnterCriticalSection(&g_cs);
    if (!g_log) g_log = fopen(g_logpath, "a");
    if (g_log) {
        SYSTEMTIME t; GetLocalTime(&t);
        fprintf(g_log, "%02d:%02d:%02d.%03d ", t.wHour, t.wMinute, t.wSecond, t.wMilliseconds);
        va_list ap; va_start(ap, fmt); vfprintf(g_log, fmt, ap); va_end(ap);
        fputc('\n', g_log); fflush(g_log);
    }
    LeaveCriticalSection(&g_cs);
}

/* ffx-api ffxDispatchDescUpscale offsets (FSR 3.1), confirmed against the game's code */
#define D_TYPE      0x000
#define D_DEPTH     0x048
#define D_MV        0x078
#define D_JITTER    0x168
#define D_MVSCALE   0x170
#define D_RENDER    0x178
#define D_UPSCALE   0x180
#define D_FRAMEMS   0x190
#define D_RESET     0x198
#define D_NEAR      0x19c
#define D_FAR       0x1a0
#define D_FOV       0x1a4
/* FfxApiResource: +0 resource ptr, +8 type, +0xc format, +0x10 width, +0x14 height */

static volatile LONG64 g_calls;
static volatile float g_game_vfov;
static volatile float g_persp_applied;     /* v50: the shape the game's 16:9 viewports were last given by the lens hook (0 = left alone) */
static volatile float g_scene_asp;         /* v50: the same, noted at the upscaler call = the shape of the scene picture being made */
static void ring_match_render(const uint8_t *d);
static volatile DWORD g_ffx_tid, g_present_tid; static volatile LONG64 g_ffx_calls, g_ffx_between[4];
static volatile LONG64 g_ffx_qpc, g_lag_sum_us, g_lag_n;   /* v20: upscaler call -> next present, microseconds */
static volatile LONG g_force_reset; static float g_last_applied_yaw, g_last_applied_pitch;
static volatile LONG g_hold_reset = 1, g_resets_asked, g_resets_held;   /* v58 */
static uint64_t g_lastlog;
static float g_lastfov = -1.f;
/* v35: 3D depth */
static __thread int t_inffx;                  /* inside the game's upscaler call (LarpCity calls DLSS from in there) */
static void *volatile g_depth_res;            /* the game's depth as a PC ID3D12Resource (ffx desc depth +0xb8 -> +0x18) */
static volatile LONG g_fill = 1;   /* v65: 1 = the new edge fill (F11 switches to the fill as it was up to v64 and back) */
static volatile LONG g_mir = 1;    /* v67: 1 = car mirrors as windows (F12 switches to flat, as up to v66, and back) */
static volatile LONG64 g_fill_n;   /* eye pictures drawn with the new fill */
static volatile float g_ffx_fov;   /* v66 */
static volatile float g_ffx_jit[2];   /* v65: the upscaler's jitter of this frame, in render pixels */
static volatile float g_ffx_near = 0.1f, g_ffx_far = 10000.f;   /* real near/far (the desc holds them swapped: inverted depth) */
static volatile LONG g_st_mode = 1;           /* numpad 4: 1 = 3D depth (default again in v38), 0 = mono, 2 = depth picture (check), 3 = AER (v37; run 37: the tester: not playable, each eye at half rate) */
static volatile LONG g_aer_swap;              /* v37 numpad -: swap the AER eyes */
static volatile LONG g_aer_next;              /* v37: the eye the next published frame is moved to */
static volatile LONG g_aer_ready;             /* v37: the two held eye pictures exist */
static volatile LONG g_present_eye = -1;      /* v37: eye of the frame being presented (-1 = centre) */
static volatile LONG64 g_aer_posok, g_aer_posfix, g_aer_posbad, g_aer_posmm, g_aer_set[2];
static volatile double g_aer_fbs; static volatile LONG64 g_aer_fbn;   /* v37: does the game's camera follow our eye shift? */
static volatile LONG g_out_on;
static int st_depth_mode(void) { LONG m = g_st_mode; return m == 1 || m == 2; }
static const char *st_mode_name(LONG m) { return m == 3 ? "AER (the camera moves to one eye each frame, alternating; each eye keeps its own picture)" : m == 1 ? "3D DEPTH (each eye drawn from its own position)" : m == 2 ? "DEPTH PICTURE (check: near = bright, far = dark)" : "MONO (both eyes see the same picture)"; }
static volatile LONG g_st_str = 2;            /* numpad 6: 3D strength step */
static const float g_st_strs[6] = { 0.5f, 0.75f, 1.f, 1.25f, 1.5f, 2.f };
static float g_eye_off[2][3] = { { -0.0315f, 0.f, 0.f }, { 0.0315f, 0.f, 0.f } };   /* eye position in the head (m), SteamVR */

static int readable(const void *p, size_t n) {
    MEMORY_BASIC_INFORMATION mi;
    if ((uintptr_t)p < 0x10000 || VirtualQuery(p, &mi, sizeof mi) != sizeof mi || mi.State != MEM_COMMIT ||
        (mi.Protect & (PAGE_NOACCESS | PAGE_GUARD))) return 0;
    return (uint8_t *)p + n <= (uint8_t *)mi.BaseAddress + mi.RegionSize;
}

/* record: "VRP2", frame, tick, the two viewport indices the render code picks from (RVA 0xa210d10 / 0xa210d14),
   then viewport entries 0..15 of the array at RVA 0xa94bbb0 (0x730 bytes each; near/far at +0x6d0, FOV deg at +0x6d8) */
#define VP_ARRAY 0xa94bbb0u
#define VP_STRIDE 0x730u
#define VP_COUNT 16
static void dump_params(LONG64 frame) {
    if (!g_dump) g_dump = fopen(g_dumppath, "ab");
    if (!g_dump) return;
    uint8_t *arr = g_base + VP_ARRAY;
    if (!readable(arr, VP_STRIDE * VP_COUNT)) { logf_("viewport array not readable"); return; }
    int32_t i58 = *(int32_t *)(g_base + 0xa210d10u), i5c = *(int32_t *)(g_base + 0xa210d14u);
    uint64_t hdr[4] = { 0x32505256ull, (uint64_t)frame, GetTickCount64(), ((uint64_t)(uint32_t)i5c << 32) | (uint32_t)i58 };
    fwrite(hdr, 8, 4, g_dump);
    fwrite(arr, 1, VP_STRIDE * VP_COUNT, g_dump);
    fflush(g_dump);
    static int said;
    if (!said++) {
        char b[600]; int n = 0;
        for (int k = 0; k < VP_COUNT; k++) n += snprintf(b + n, sizeof b - n, " %d:%.1f", k, *(float *)(arr + k * VP_STRIDE + 0x6d8));
        logf_("viewport indices %d / %d; FOV (deg) per entry:%s", i58, i5c, b);
    }
}

static void log_stack_once(void) {
    static int done; if (done++) return;
    uint8_t **sp = (uint8_t **)__builtin_frame_address(0);
    char buf[1200]; int n = 0; int found = 0;
    MEMORY_BASIC_INFORMATION mi;               /* stay inside the committed part of this stack */
    if (VirtualQuery(sp, &mi, sizeof mi) != sizeof mi) return;
    uint8_t **end = (uint8_t **)((uint8_t *)mi.BaseAddress + mi.RegionSize);
    for (int i = 0; i < 0x1000 && found < 24 && sp + i < end; i++) {
        uint8_t *v = sp[i];
        if (v > g_base + 0x1000 && v < g_base + 0x5f40000 && readable(v - 6, 6) &&
            (v[-5] == 0xe8 || v[-2] == 0xff || v[-3] == 0xff || v[-6] == 0xff)) {
            n += snprintf(buf + n, sizeof buf - n, " +0x%llx", (unsigned long long)(v - g_base)); found++;
        }
    }
    logf_("call chain (return addresses in the game, innermost first):%s", buf);
}

/* v33 (3D depth step 1, read-only): the upscaler's resources (colour +0x18, depth +0x48, motion +0x78, output +0x138)
   are the game's Xbox D3D12 objects as LarpCity emulates them. Look inside each for a real PC D3D12 object (vtable in
   d3d12core.dll / d3d12.dll), up to two pointers deep, and log what it is. */
static int mod_name(const void *a, char *out, int n) {
    HMODULE hm; out[0] = 0;
    if (!GetModuleHandleExA(GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT, (LPCSTR)a, &hm)) return 0;
    char full[MAX_PATH]; if (!GetModuleFileNameA(hm, full, MAX_PATH)) return 0;
    const char *b = strrchr(full, '\\'); snprintf(out, n, "%s", b ? b + 1 : full); return 1;
}
static int is_exec(const void *f);
static int is_d3d12_obj(void *o) {
    if (!readable(o, 8)) return 0; void *vt = *(void **)o; if (!readable(vt, 24)) return 0;
    char m[64]; if (!mod_name(vt, m, sizeof m)) return 0;
    if (_stricmp(m, "d3d12core.dll") && _stricmp(m, "d3d12.dll") && _stricmp(m, "d3d12sdklayers.dll")) return 0;
    /* v57: run 56 crashed calling QueryInterface on a block whose first pointer led into d3d12core.dll's DATA, not to a
       table of functions. A real object's first three entries (QueryInterface, AddRef, Release) are code. */
    for (int i = 0; i < 3; i++) if (!is_exec(((void **)vt)[i])) return 0;
    return 1;
}
static void describe_d3d12(const char *what, const char *path, void *o) {
    ID3D12Resource *r = 0; HRESULT hr = IUnknown_QueryInterface((IUnknown *)o, &IID_ID3D12Resource, (void **)&r);
    if (SUCCEEDED(hr) && r) { D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(r); D3D12_HEAP_PROPERTIES hp; D3D12_HEAP_FLAGS hf; memset(&hp, 0, sizeof hp);
        HRESULT h2 = ID3D12Resource_GetHeapProperties(r, &hp, &hf);
        logf_("depth probe: %s %s -> PC ID3D12Resource %p: dim %d %llux%u fmt %d mips %u flags 0x%x heap %d (hr 0x%lx)", what, path, (void *)r,
              rd.Dimension, (unsigned long long)rd.Width, rd.Height, rd.Format, rd.MipLevels, rd.Flags, hp.Type, (unsigned long)h2);
        ID3D12Resource_Release(r); }
    else { char m[64]; mod_name(*(void **)o, m, sizeof m); logf_("depth probe: %s %s -> D3D12 object %p (vtable in %s), not a resource (hr 0x%lx)", what, path, o, m, (unsigned long)hr); }
}
static void probe_resource(const char *what, void *res) {
    char m[64] = "?"; int found = 0;
    if (!readable(res, 8)) { logf_("depth probe: %s handle %p not readable", what, res); return; }
    mod_name(*(void **)res, m, sizeof m);
    logf_("depth probe: %s handle %p, vtable %p in %s", what, res, *(void **)res, m[0] ? m : "(no module)");
    if (is_d3d12_obj(res)) { describe_d3d12(what, "(itself)", res); return; }
    if (!readable(res, 0x200)) return;
    for (int i = 0; i < 0x200 / 8 && found < 6; i++) {
        void *p = ((void **)res)[i];
        if (is_d3d12_obj(p)) { char path[32]; snprintf(path, sizeof path, "+0x%x", i * 8); describe_d3d12(what, path, p); found++; continue; }
        if (readable(p, 0x100) && !mod_name(p, m, sizeof m)) {   /* heap memory: one level deeper */
            for (int k = 0; k < 0x100 / 8 && found < 6; k++) { void *q = ((void **)p)[k];
                if (is_d3d12_obj(q)) { char path[32]; snprintf(path, sizeof path, "+0x%x -> +0x%x", i * 8, k * 8); describe_d3d12(what, path, q); found++; } } }
    }
    if (!found) logf_("depth probe: %s: no PC D3D12 object within two pointers", what);
}
static void ngx_probe(uint8_t *d) {   /* v34: where a depth copy can go: the upscaler's command list, or LarpCity's DLSS call */
    void *cl = *(void **)(d + 0x10); char m[64] = "?";
    if (readable(cl, 8)) { mod_name(*(void **)cl, m, sizeof m); logf_("depth probe: command list handle %p, vtable in %s", cl, m);
        int found = 0;
        if (readable(cl, 0x200)) for (int i = 0; i < 0x200 / 8 && found < 4; i++) { void *p = ((void **)cl)[i];
            void *cands[1] = { p }; void *q = 0;
            if (is_d3d12_obj(p)) q = p;
            if (q) { ID3D12GraphicsCommandList *gl = 0; HRESULT hr = IUnknown_QueryInterface((IUnknown *)q, &IID_ID3D12GraphicsCommandList, (void **)&gl);
                logf_("depth probe: command list +0x%x -> D3D12 object %p: %s (type %d)", i * 8, q, SUCCEEDED(hr) ? "ID3D12GraphicsCommandList" : "not a command list", SUCCEEDED(hr) && gl ? (int)ID3D12GraphicsCommandList_GetType(gl) : -1);
                if (SUCCEEDED(hr) && gl) ID3D12GraphicsCommandList_Release(gl); found++; }
            else if (readable(p, 0x100) && !mod_name(p, m, sizeof m)) for (int k = 0; k < 0x100 / 8 && found < 4; k++) { void *r = ((void **)p)[k];
                if (is_d3d12_obj(r)) { ID3D12GraphicsCommandList *gl = 0; HRESULT hr = IUnknown_QueryInterface((IUnknown *)r, &IID_ID3D12GraphicsCommandList, (void **)&gl);
                    logf_("depth probe: command list +0x%x -> +0x%x -> D3D12 object %p: %s (type %d)", i * 8, k * 8, r, SUCCEEDED(hr) ? "ID3D12GraphicsCommandList" : "not a command list", SUCCEEDED(hr) && gl ? (int)ID3D12GraphicsCommandList_GetType(gl) : -1);
                    if (SUCCEEDED(hr) && gl) ID3D12GraphicsCommandList_Release(gl); found++; } } }
        if (!found) logf_("depth probe: command list: no PC D3D12 object within two pointers"); }
    static const char *mods[4] = { "_nvngx.dll", "nvngx.dll", "nvngx_dlss.dll", "nvngx_dlssg.dll" };
    for (int i = 0; i < 4; i++) { HMODULE h = GetModuleHandleA(mods[i]); logf_("depth probe: %s %s %p", mods[i], h ? "loaded at" : "not loaded", (void *)h); }
    HMODULE ng = GetModuleHandleA("_nvngx.dll"); HMODULE lx = GetModuleHandleA(NULL);
    static const char *ex[3] = { "NVSDK_NGX_D3D12_EvaluateFeature", "NVSDK_NGX_D3D12_EvaluateFeature_C", "NVSDK_NGX_D3D12_CreateFeature" };
    for (int i = 0; ng && i < 3; i++) { uint8_t *f = (uint8_t *)GetProcAddress(ng, ex[i]); if (!f) { logf_("depth probe: %s not exported", ex[i]); continue; }
        logf_("depth probe: %s at %p: %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x %02x", ex[i], f,
              f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7], f[8], f[9], f[10], f[11], f[12], f[13], f[14], f[15]);
        /* is the address kept in larp.exe's data (a pointer we could swap instead of patching code)? */
        IMAGE_DOS_HEADER *dh = (IMAGE_DOS_HEADER *)lx; IMAGE_NT_HEADERS64 *nh = (IMAGE_NT_HEADERS64 *)((uint8_t *)lx + dh->e_lfanew);
        IMAGE_SECTION_HEADER *sh = IMAGE_FIRST_SECTION(nh); int hits = 0;
        for (int k = 0; k < nh->FileHeader.NumberOfSections; k++) { if (!(sh[k].Characteristics & IMAGE_SCN_MEM_WRITE)) continue;
            uint64_t *a = (uint64_t *)((uint8_t *)lx + sh[k].VirtualAddress); size_t nq = sh[k].Misc.VirtualSize / 8;
            for (size_t q = 0; q < nq && hits < 4; q++) if (a[q] == (uint64_t)(uintptr_t)f) { logf_("depth probe:   kept in larp.exe at +0x%llx", (unsigned long long)((uint8_t *)(a + q) - (uint8_t *)lx)); hits++; } }
        if (!hits) logf_("depth probe:   not kept in larp.exe's writable data"); }
}
static void depth_probe(uint8_t *d) {
    static int runs; static uint64_t last; uint64_t now = GetTickCount64();
    if (runs >= 4 || (runs && now - last < 30000)) return;
    runs++; last = now;
    if (runs == 1) ngx_probe(d);
    static const struct { const char *n; int off; } rr[4] = { { "colour", 0x18 }, { "depth", 0x48 }, { "motion", 0x78 }, { "output", 0x138 } };
    for (int i = 0; i < 4; i++) { uint32_t *ds = (uint32_t *)(d + rr[i].off + 8);
        logf_("depth probe run %d: %s: ffx type %u fmt %u %ux%u state 0x%x", runs, rr[i].n, ds[0], ds[1], ds[2], ds[3], *(uint32_t *)(d + rr[i].off + 0x28));
        probe_resource(rr[i].n, *(void **)(d + rr[i].off)); }
}
int32_t hook_ffxDispatch(void *ctx, void *descv) {
    uint8_t *d = (uint8_t *)descv;
    LONG64 n = InterlockedIncrement64(&g_calls);
    if (d && *(uint64_t *)(d + D_TYPE) == 0x10001ull) {
        uint64_t now = GetTickCount64();
        float fov = *(float *)(d + D_FOV);
        int fovjump = g_lastfov >= 0 && fabsf(fov - g_lastfov) > 0.05f;
        if (n == 1 || now - g_lastlog >= 1000 || fovjump) {
            g_lastlog = now; g_lastfov = fov;
            log_stack_once();
            static uint64_t lastdump;
            (void)lastdump;   /* v35: viewport snapshots (vrprobe-view.bin) no longer written: not needed any more, and the file had grown past 200 MB */
            uint32_t *rs = (uint32_t *)(d + D_RENDER), *us = (uint32_t *)(d + D_UPSCALE);
            float *j = (float *)(d + D_JITTER), *mvs = (float *)(d + D_MVSCALE);
            uint32_t *dep = (uint32_t *)(d + D_DEPTH + 8), *mv = (uint32_t *)(d + D_MV + 8);
            uintptr_t ret = (uintptr_t)__builtin_return_address(0);
            logf_("frame %lld%s fov %.4f rad (%.1f deg) near %.4f far %.1f ms %.2f render %ux%u out %ux%u "
                  "jitter %.3f,%.3f mvscale %.1f,%.1f depth fmt %u %ux%u mv fmt %u %ux%u reset %u ret +0x%llx params %p",
                  (long long)n, fovjump ? " FOV-CHANGE" : "", fov, fov * 57.29578f,
                  *(float *)(d + D_NEAR), *(float *)(d + D_FAR), *(float *)(d + D_FRAMEMS),
                  rs[0], rs[1], us[0], us[1], j[0], j[1], mvs[0], mvs[1],
                  dep[1], dep[2], dep[3], mv[1], mv[2], mv[3], d[D_RESET],
                  (unsigned long long)(ret - (uintptr_t)g_base), g_rbx);
        }
    }
    /* v57: the depth probe (v33/v34 diagnostic, long answered: Vodka keeps the PC resource at +0xb0 -> +0x18) is retired; it
       walked the runtime's objects on guesswork at every start and crashed run 56 */
    if (d && *(uint64_t *)(d + D_TYPE) == 0x10001ull) { g_game_vfov = *(float *)(d + D_FOV); g_scene_asp = g_persp_applied; if (g_base) ring_match_render(d); g_ffx_tid = GetCurrentThreadId(); { LARGE_INTEGER q; QueryPerformanceCounter(&q); g_ffx_qpc = q.QuadPart; } InterlockedIncrement64(&g_ffx_calls); }
    if (g_force_reset && d && *(uint64_t *)(d + D_TYPE) == 0x10001ull && (g_last_applied_yaw != 0.f || g_last_applied_pitch != 0.f))
        d[D_RESET] = 1;
    /* v58: CAMERA CUTS. At a cut (view change, the phone's camera, ...) the game sets the upscaler's reset flag; the runtime hands
       it to DLSS, whose picture then restarts from nothing: black, then dark and blurred for about 8 pictures (the tester's recording
       of run 58). The flag is held back here (the upscaler keeps its history through the cut), except in the first seconds
       and when the picture's size changes. File vrprobe-reset.txt holding "off": the game's flag is passed on as it is. */
    if (d && *(uint64_t *)(d + D_TYPE) == 0x10001ull) {
        static uint32_t ls[4]; static LONG nl; uint32_t *rs = (uint32_t *)(d + D_RENDER), *us = (uint32_t *)(d + D_UPSCALE);
        int same = ls[0] == rs[0] && ls[1] == rs[1] && ls[2] == us[0] && ls[3] == us[1];
        ls[0] = rs[0]; ls[1] = rs[1]; ls[2] = us[0]; ls[3] = us[1];
        if (d[D_RESET] && !(g_force_reset && (g_last_applied_yaw != 0.f || g_last_applied_pitch != 0.f))) {
            int hold = g_hold_reset && same && g_calls > 300;
            InterlockedIncrement(&g_resets_asked);
            if (hold) { d[D_RESET] = 0; InterlockedIncrement(&g_resets_held); }
            if (nl++ < 300) logf_("camera cut: the game asked the upscaler to start over at frame %lld (jitter %.3f,%.3f): %s", (long long)g_calls,
                ((float *)(d + D_JITTER))[0], ((float *)(d + D_JITTER))[1],
                hold ? "HELD BACK (the picture keeps its history, no black)" : !g_hold_reset ? "passed on (vrprobe-reset.txt says off)" : !same ? "passed on (the picture's size changed)" : "passed on (first seconds)");
        }
    }
    if (d && *(uint64_t *)(d + D_TYPE) == 0x10001ull) {   /* v35: the depth of this frame, and its near/far */
        float a = *(float *)(d + D_NEAR), b = *(float *)(d + D_FAR), n = a < b ? a : b, f = a < b ? b : a;
        if (n > 0.001f && n < 5.f) { g_ffx_near = n; g_ffx_far = f > 2.f * n ? f : 10000.f; }
        g_ffx_fov = *(float *)(d + D_FOV);   /* v66 */
        { float jx = ((float *)(d + D_JITTER))[0], jy = ((float *)(d + D_JITTER))[1];   /* v65 */
          if (jx > -1.f && jx < 1.f && jy > -1.f && jy < 1.f) { g_ffx_jit[0] = jx; g_ffx_jit[1] = jy; } else { g_ffx_jit[0] = 0.f; g_ffx_jit[1] = 0.f; } }
        void *h = *(void **)(d + D_DEPTH), *r = 0; static void *lr; static int nlog;
        /* v53: the runtime's object for the game's depth keeps its PC resource at +0xb8 -> +0x18 in LarpCity 1.3.0 and at
           +0xb0 -> +0x18 in Vodka (run 51's depth probe); the first of the two that is a D3D12 object is taken */
        static const int hoff[2] = { 0xb8, 0xb0 }; static int lwh = -1; int wh = -1;
        if (readable(h, 0xc0)) for (int k = 0; k < 2 && wh < 0; k++) { void *pp = *(void **)((uint8_t *)h + hoff[k]);
            if (readable(pp, 0x20)) { void *c = *(void **)((uint8_t *)pp + 0x18); if (c && (c == lr || is_d3d12_obj(c))) { r = c; wh = k; } } }
        if (r != lr || wh != lwh) { void *ok = r; lr = r; lwh = wh;
            if (nlog++ < 20) { if (ok) logf_("3D depth: the game's depth handle %p -> PC resource %p (kept at +0x%x: %s)", h, r, hoff[wh], wh ? "Vodka's place" : "LarpCity's place");
                               else logf_("3D depth: the game's depth handle %p holds no PC resource at +0xb8 or +0xb0: no 3D until it does", h); }
            g_depth_res = ok; }
    }
    ffxDispatch_t fn = g_orig;
    if (g_slot) { void *v = *g_slot; if (v && v != (void *)hook_entry) { fn = (ffxDispatch_t)v;
        if (v != g_slot_last) { void *was = g_slot_last; g_slot_last = v; if (was) logf_("ffxDispatch import now goes to %p (was %p): following it", v, was); } } }
    t_inffx++; int32_t rv = fn(ctx, descv); t_inffx--;
    return rv;
}

static int is_exec(const void *f) {
    MEMORY_BASIC_INFORMATION mi;
    if (!f || VirtualQuery(f, &mi, sizeof mi) != sizeof mi || mi.State != MEM_COMMIT) return 0;
    return (mi.Protect & (PAGE_EXECUTE | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY)) != 0;
}

/* The runner maps the exe more than once (a data copy and the real image). Take the copy whose
   ffxDispatch import points at executable code outside the image: that is the one the game runs. */
static uint8_t *find_game(int log) {
    MEMORY_BASIC_INFORMATION mi; uint8_t *p = 0;
    while (VirtualQuery(p, &mi, sizeof mi) == sizeof mi) {
        uint8_t *b = (uint8_t *)mi.BaseAddress;
        if (mi.State == MEM_COMMIT && !(mi.Protect & (PAGE_NOACCESS | PAGE_GUARD)) && mi.RegionSize >= 0x1000
            && b[0] == 'M' && b[1] == 'Z') {
            uint32_t pe = *(uint32_t *)(b + 0x3c);
            if (pe < 0x800 && *(uint32_t *)(b + pe) == 0x4550 &&
                *(uint32_t *)(b + pe + 8) == EXE_STAMP && *(uint32_t *)(b + pe + 0x50) == EXE_SIZE) {
                void *f = 0; MEMORY_BASIC_INFORMATION si;
                void **slot = (void **)(b + RVA_IAT_FFXDISPATCH);
                if (VirtualQuery(slot, &si, sizeof si) == sizeof si && si.State == MEM_COMMIT &&
                    !(si.Protect & (PAGE_NOACCESS | PAGE_GUARD))) f = *slot;
                int ok = is_exec(f) && ((uint8_t *)f < b || (uint8_t *)f >= b + EXE_SIZE);
                if (log) logf_("copy of the exe at %p: import %p %s", b, f, ok ? "(live: this one)" : "(not live)");
                if (ok) return b;
            }
        }
        p = b + mi.RegionSize;
        if ((uintptr_t)p >= 0x7fffffff0000ull) break;
    }
    return 0;
}

static void dump_bytes(const char *what, const void *p) {
    const uint8_t *b = (const uint8_t *)p; char hex[16 * 3 + 1]; hex[0] = 0;
    MEMORY_BASIC_INFORMATION mi;
    if (!p || VirtualQuery(p, &mi, sizeof mi) != sizeof mi || mi.State != MEM_COMMIT || (mi.Protect & (PAGE_NOACCESS | PAGE_GUARD))) {
        logf_("%s %p: not readable", what, p); return;
    }
    for (int i = 0; i < 16; i++) sprintf(hex + i * 3, "%02x ", b[i]);
    logf_("%s %p: %s (protect 0x%lx)", what, p, hex, mi.Protect);
}


/* ---- who writes the camera? hardware watches on viewport entries (debug registers) ----
   v7: follows copies back to their source. Level 0 watches the viewport array. If the
   write comes from a copy routine outside the game, we find the game's call on the stack,
   put an execute breakpoint on that call to read its (dst, src, size) arguments, and then
   watch the matching source address. Up to 4 levels. Read-only: nothing is changed. */
#define WATCH_MAX 48
#define TEXT_LO 0x1000u
#define TEXT_HI 0x5f40000u
typedef struct { uintptr_t rip, caller, caller2; int what; volatile LONG cnt; DWORD64 r[8]; } hit_t;
static hit_t g_hits[WATCH_MAX]; static volatile LONG g_nhits;
static volatile LONG g_watch_mode;            /* 1 = write watch, 2 = execute breakpoint */
static uintptr_t g_watch_addr[4]; static int g_watch_n;
typedef struct { DWORD64 rcx, rdx, r8; volatile LONG cnt; } callargs_t;
static callargs_t g_args[16]; static volatile LONG g_nargs;
static int call_len_before(uintptr_t v) {   /* length of a call instruction ending at v, or 0 */
    uint8_t *p = (uint8_t *)v;
    if (p[-5] == 0xe8) return 5;
    if (p[-6] == 0xff && p[-5] == 0x15) return 6;
    if (p[-2] == 0xff && (p[-1] & 0xf8) == 0xd0) return 2;
    if (p[-3] == 0x41 && p[-2] == 0xff && (p[-1] & 0xf8) == 0xd0) return 3;
    if (p[-3] == 0xff && (p[-2] & 0xf8) == 0x50) return 3;   /* call [reg+disp8] */
    if (p[-6] == 0xff && (p[-5] & 0xf8) == 0x90) return 6;   /* call [reg+disp32] */
    return 0;
}
static int in_text(uintptr_t v) { return v >= (uintptr_t)g_base + TEXT_LO + 8 && v < (uintptr_t)g_base + TEXT_HI; }
static void stack_callers(uintptr_t rsp, uintptr_t *c1, uintptr_t *c2) {
    NT_TIB *tib = (NT_TIB *)NtCurrentTeb();
    uintptr_t hi = (uintptr_t)tib->StackBase, lo = (uintptr_t)tib->StackLimit;
    *c1 = *c2 = 0;
    if (rsp < lo || rsp >= hi) return;
    for (int i = 0; i < 64 && rsp + i * 8 + 8 <= hi; i++) {
        uintptr_t v = ((uintptr_t *)rsp)[i];
        if (in_text(v) && call_len_before(v)) { if (!*c1) *c1 = v; else { *c2 = v; return; } }
    }
}
static LONG CALLBACK watch_veh(EXCEPTION_POINTERS *ep) {
    if (ep->ExceptionRecord->ExceptionCode != EXCEPTION_SINGLE_STEP) return EXCEPTION_CONTINUE_SEARCH;
    CONTEXT *c = ep->ContextRecord;
    DWORD64 dr6 = c->Dr6;
    if (!(dr6 & 0xf) || !g_watch_mode) return EXCEPTION_CONTINUE_SEARCH;
    int which = (dr6 & 1) ? 0 : (dr6 & 2) ? 1 : (dr6 & 4) ? 2 : 3;
    if (g_watch_mode == 2) {                 /* execute breakpoint on the game's call: record its args */
        if ((uintptr_t)c->Rip == g_watch_addr[0]) {
            int i;
            for (i = 0; i < 16 && i < g_nargs; i++)
                if (g_args[i].rcx == c->Rcx && g_args[i].rdx == c->Rdx && g_args[i].r8 == c->R8) { InterlockedIncrement(&g_args[i].cnt); break; }
            if (i == g_nargs && i < 16) {
                LONG k = InterlockedIncrement(&g_nargs) - 1;
                if (k < 16) { g_args[k].rcx = c->Rcx; g_args[k].rdx = c->Rdx; g_args[k].r8 = c->R8; g_args[k].cnt = 1; }
            }
        }
        c->EFlags |= 0x10000;                /* resume flag: run the instruction once without re-trapping */
        c->Dr6 = 0;
        return EXCEPTION_CONTINUE_EXECUTION;
    }
    uintptr_t rip = (uintptr_t)c->Rip, c1 = 0, c2 = 0;   /* rip = the instruction after the write */
    if (!(rip >= (uintptr_t)g_base && rip < (uintptr_t)g_base + EXE_SIZE)) stack_callers((uintptr_t)c->Rsp, &c1, &c2);
    LONG n = g_nhits; int i;
    for (i = 0; i < n && i < WATCH_MAX; i++)
        if (g_hits[i].rip == rip && g_hits[i].what == which && g_hits[i].caller == c1) { InterlockedIncrement(&g_hits[i].cnt); break; }
    if (i == n && n < WATCH_MAX) {
        LONG k = InterlockedIncrement(&g_nhits) - 1;
        if (k < WATCH_MAX) {
            hit_t *h = &g_hits[k];
            h->caller = c1; h->caller2 = c2; h->what = which;
            h->r[0] = c->Rax; h->r[1] = c->Rcx; h->r[2] = c->Rdx; h->r[3] = c->R8;
            h->r[4] = c->R9; h->r[5] = c->Rsi; h->r[6] = c->Rdi; h->r[7] = c->Rsp;
            h->cnt = 1; MemoryBarrier(); h->rip = rip;
        }
    }
    c->Dr6 = 0;
    return EXCEPTION_CONTINUE_EXECUTION;
}
static void set_watch_all_threads(int on, DWORD64 dr7) {
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0);
    if (snap == INVALID_HANDLE_VALUE) return;
    THREADENTRY32 te; te.dwSize = sizeof te; DWORD me = GetCurrentThreadId(), pid = GetCurrentProcessId(); int n = 0;
    for (BOOL ok = Thread32First(snap, &te); ok; ok = Thread32Next(snap, &te)) {
        if (te.th32OwnerProcessID != pid || te.th32ThreadID == me) continue;
        HANDLE t = OpenThread(THREAD_GET_CONTEXT | THREAD_SET_CONTEXT | THREAD_SUSPEND_RESUME, FALSE, te.th32ThreadID);
        if (!t) continue;
        if (SuspendThread(t) != (DWORD)-1) {
            CONTEXT c; memset(&c, 0, sizeof c); c.ContextFlags = CONTEXT_DEBUG_REGISTERS;
            if (GetThreadContext(t, &c)) {
                if (on) { c.Dr0 = g_watch_addr[0]; c.Dr1 = g_watch_addr[1]; c.Dr2 = g_watch_addr[2]; c.Dr3 = g_watch_addr[3]; c.Dr7 = dr7; }
                else { c.Dr0 = c.Dr1 = c.Dr2 = c.Dr3 = 0; c.Dr7 = 0; }
                if (SetThreadContext(t, &c)) n++;
            }
            ResumeThread(t);
        }
        CloseHandle(t);
    }
    CloseHandle(snap);
    if (!on || g_watch_mode != 2) logf_("  %s on %d threads", on ? "watch set" : "watch cleared", n);
}
static void where(char *out, size_t cap, uintptr_t a) {   /* "game +0x..", "module+0x..", or the memory type */
    if (a >= (uintptr_t)g_base && a < (uintptr_t)g_base + EXE_SIZE) { snprintf(out, cap, "game +0x%llx", (unsigned long long)(a - (uintptr_t)g_base)); return; }
    HMODULE m = 0; char nm[MAX_PATH] = "";
    if (GetModuleHandleExA(GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT, (LPCSTR)a, &m) && m) {
        GetModuleFileNameA(m, nm, MAX_PATH); char *s = strrchr(nm, '\\');
        snprintf(out, cap, "%s+0x%llx", s ? s + 1 : nm, (unsigned long long)(a - (uintptr_t)m)); return;
    }
    MEMORY_BASIC_INFORMATION mi;
    if (VirtualQuery((void *)a, &mi, sizeof mi))
        snprintf(out, cap, "%p (%s, region %p)", (void *)a, mi.Type == MEM_IMAGE ? "image" : mi.Type == MEM_MAPPED ? "mapped" : mi.Type == MEM_PRIVATE ? "private" : "?", mi.AllocationBase);
    else snprintf(out, cap, "%p", (void *)a);
}
static const char *g_names[4];
/* one level: write-watch the given addresses; returns the best hit for address 0 (or -1) */
static int watch_level(int level, int ms) {
    g_nhits = 0; memset(g_hits, 0, sizeof g_hits);
    DWORD64 dr7 = 0;
    for (int i = 0; i < g_watch_n; i++) dr7 |= (1ull << (i * 2)) | (0xdull << (16 + i * 4));   /* write, 4 bytes */
    char w[160];
    for (int i = 0; i < g_watch_n; i++) { where(w, sizeof w, g_watch_addr[i]); logf_("level %d watch %d (%s): %s", level, i, g_names[i], w); }
    g_watch_mode = 1;
    set_watch_all_threads(1, dr7);
    Sleep(ms);
    set_watch_all_threads(0, 0);
    Sleep(200); g_watch_mode = 0;
    int best = -1; LONG bestc = 0, n = g_nhits; if (n > WATCH_MAX) n = WATCH_MAX;
    for (int i = 0; i < n; i++) {
        hit_t *h = &g_hits[i]; if (!h->rip) continue;
        char a[160], b[160] = "", d[160] = "";
        where(a, sizeof a, h->rip);
        if (h->caller) where(b, sizeof b, h->caller);
        if (h->caller2) where(d, sizeof d, h->caller2);
        logf_("  writer of %s: %s (%ld writes)%s%s%s%s", g_names[h->what], a, h->cnt, h->caller ? " called from " : "", b, h->caller2 ? " <- " : "", d);
        if (i < 24) logf_("    regs rax %llx rcx %llx rdx %llx r8 %llx r9 %llx rsi %llx rdi %llx rsp %llx",
              h->r[0], h->r[1], h->r[2], h->r[3], h->r[4], h->r[5], h->r[6], h->r[7]);
        if (h->what == 0 && h->cnt > bestc) { bestc = h->cnt; best = i; }
    }
    if (!n) logf_("  no writes seen");
    return best;
}
static void run_watch_pub(void) {
    uint8_t *pf = g_base + RVA_PUBFRAME;
    logf_("write-trace of the published camera frame (5 s)");
    g_watch_addr[0] = (uintptr_t)(pf + 0x10); g_watch_addr[1] = (uintptr_t)(pf + 0x30);
    g_watch_addr[2] = g_watch_addr[3] = 0; g_watch_n = 2;
    g_names[0] = "published forward.x"; g_names[1] = "published pos.x";
    void *hv = AddVectoredExceptionHandler(1, watch_veh);
    watch_level(0, 5000);
    RemoveVectoredExceptionHandler(hv);
    logf_("write-trace done");
}
static void run_watch(void) {
    uint8_t *vp = g_base + 0xa94bbb0u;
    logf_("write-trace start (v7): keep playing, about a minute");
    g_watch_addr[0] = (uintptr_t)(vp + 0xf0);            g_watch_addr[1] = (uintptr_t)(vp + 0x6d8);
    g_watch_addr[2] = (uintptr_t)(vp + 0x730 + 0xf0);    g_watch_addr[3] = (uintptr_t)(vp + 0x730 + 0x6d8);
    g_watch_n = 4;
    g_names[0] = "vp0 camera pos.x"; g_names[1] = "vp0 FOV"; g_names[2] = "vp1 camera pos.x"; g_names[3] = "vp1 FOV";
    void *hv = AddVectoredExceptionHandler(1, watch_veh);
    for (int level = 0; level < 4; level++) {
        int best = watch_level(level, level == 0 ? 6000 : 8000);
        if (best < 0) { logf_("level %d: nothing to follow", level); break; }
        hit_t *h = &g_hits[best];
        if (h->rip >= (uintptr_t)g_base && h->rip < (uintptr_t)g_base + EXE_SIZE) {
            logf_("level %d: game code writes it directly at +0x%llx: that's the one to study", level, (unsigned long long)(h->rip - (uintptr_t)g_base));
            /* keep following only if the target looks like a plain copy from a register source */
            break;
        }
        if (!h->caller) { logf_("level %d: copy routine with no game caller found on the stack", level); break; }
        uintptr_t callat = h->caller - call_len_before(h->caller);
        uintptr_t target = g_watch_addr[0];
        /* execute breakpoint on the game's call: what (dst, src, size) does it pass? */
        g_nargs = 0; memset(g_args, 0, sizeof g_args);
        g_watch_addr[0] = callat; g_watch_addr[1] = g_watch_addr[2] = g_watch_addr[3] = 0;
        g_watch_mode = 2;
        logf_("level %d: breaking on the game's call at +0x%llx for 3 s", level, (unsigned long long)(callat - (uintptr_t)g_base));
        set_watch_all_threads(1, 1);  /* L0, execute */
        Sleep(3000);
        set_watch_all_threads(0, 0);
        Sleep(200); g_watch_mode = 0;
        LONG na = g_nargs; if (na > 16) na = 16;
        int nsrc = 0; uintptr_t srcs[4];
        for (int i = 0; i < na; i++) {
            char a[160], b[160]; where(a, sizeof a, (uintptr_t)g_args[i].rcx); where(b, sizeof b, (uintptr_t)g_args[i].rdx);
            logf_("  call args: dst %s, src %s, size 0x%llx (%ld calls)", a, b, (unsigned long long)g_args[i].r8, g_args[i].cnt);
            if (target >= g_args[i].rcx && target < g_args[i].rcx + g_args[i].r8 && g_args[i].r8 < 0x1000000 && nsrc < 4) {
                uintptr_t s = (uintptr_t)g_args[i].rdx + (target - (uintptr_t)g_args[i].rcx);
                int dup = 0; for (int j = 0; j < nsrc; j++) if (srcs[j] == s) dup = 1;
                if (!dup) srcs[nsrc++] = s;
            }
        }
        if (!nsrc) { logf_("level %d: no call copies into the watched address; stopping", level); break; }
        static const char *lv[4] = { "source A of camera pos.x", "source B", "source C", "source D" };
        for (int i = 0; i < 4; i++) { g_watch_addr[i] = i < nsrc ? srcs[i] : 0; g_names[i] = lv[i]; }
        g_watch_n = nsrc;
    }
    RemoveVectoredExceptionHandler(hv);
    logf_("write-trace done");
}

/* ---- test 2 (v8): turn the game's render camera from outside ----
   Hooks grcViewport::SetCameraMtx (game +0x875d90: rcx = viewport, rdx = 4x4 camera matrix,
   rows right/forward/up/position, Z up). Only the main viewport (*(game+0xa94d9f0) + 0x10) is
   changed, and only while an offset is set with the numpad keys. With no offset it passes
   everything through untouched. */
#define RVA_SETCAM   0x875d90u
#define RVA_MAINVPO  0xa94d9f0u
typedef void (*setcam_t)(void *vp, const float *m, uint8_t flag);
static setcam_t g_setcam_tramp;
static volatile float g_yaw, g_pitch;          /* degrees, set by keys */
static volatile LONG g_sweep;                   /* 1 = automatic look-around */
static volatile LONG64 g_cam_main, g_cam_other, g_cam_changed;
static void rot_axis(float *v, const float *k, float c, float s) {   /* Rodrigues, k unit */
    float d = k[0]*v[0] + k[1]*v[1] + k[2]*v[2];
    float x = k[1]*v[2] - k[2]*v[1], y = k[2]*v[0] - k[0]*v[2], z = k[0]*v[1] - k[1]*v[0];
    float r0 = v[0]*c + x*s + k[0]*d*(1-c), r1 = v[1]*c + y*s + k[1]*d*(1-c), r2 = v[2]*c + z*s + k[2]*d*(1-c);
    v[0] = r0; v[1] = r1; v[2] = r2;
}
/* who asks for the main camera? (v9) distinct return addresses, with a stack chain for each */
#define CC_MAX 8
static uintptr_t g_cc_ret[CC_MAX], g_cc_chain[CC_MAX][10]; static volatile LONG g_cc_cnt[CC_MAX]; static int g_cc_flag[CC_MAX];
static volatile LONG g_cc_n; static volatile LONG g_cc_logged;
static void record_cam_caller(uintptr_t ret, uintptr_t fp, uint8_t flag) {
    LONG n = g_cc_n; if (n > CC_MAX) n = CC_MAX;
    for (int i = 0; i < n; i++) if (g_cc_ret[i] == ret) { InterlockedIncrement(&g_cc_cnt[i]); return; }
    if (n >= CC_MAX) return;
    LONG k = InterlockedIncrement(&g_cc_n) - 1; if (k >= CC_MAX) return;
    NT_TIB *tib = (NT_TIB *)NtCurrentTeb(); uintptr_t hi = (uintptr_t)tib->StackBase; int m = 0;
    for (int i = 0; i < 400 && fp + i * 8 + 8 <= hi && m < 10; i++) {
        uintptr_t v = ((uintptr_t *)fp)[i];
        if (in_text(v) && call_len_before(v)) g_cc_chain[k][m++] = v;
    }
    g_cc_flag[k] = flag; g_cc_cnt[k] = 1; MemoryBarrier(); g_cc_ret[k] = ret;
}
static void log_cam_callers(void) {
    LONG n = g_cc_n; if (n > CC_MAX) n = CC_MAX;
    for (int i = g_cc_logged; i < n; i++) {
        if (!g_cc_ret[i]) return;
        char buf[400]; int o = 0;
        for (int j = 0; j < 10 && g_cc_chain[i][j]; j++) o += snprintf(buf + o, sizeof buf - o, " +0x%llx", (unsigned long long)(g_cc_chain[i][j] - (uintptr_t)g_base));
        logf_("main camera set from game +0x%llx (flag %d); stack:%s", (unsigned long long)(g_cc_ret[i] - (uintptr_t)g_base), g_cc_flag[i], buf);
        g_cc_logged = i + 1;
    }
}
static volatile LONG g_zoom_on = 1, g_zoom_reset; static volatile float g_zoom_mag = 1.f;   /* v27: numpad . zoom on/off; recentre restarts the normal-view estimate */
static volatile LONG g_nogame;              /* v64: the game publishes camera frames but draws no game pictures (map, pause): its own camera and FOV, like screen mode */
static volatile LONG g_screen;              /* v34: numpad *: flat screen mode (settings, photo mode, weapon wheel, prompts) */
static volatile LONG g_hud = 6;            /* v60: default = lined up (6); v44: numpad -: the HUD layer's width in the headset (g_hud_wdeg); 0 = off (HUD stays in the game picture, v43) */
static const float g_hud_wdeg[7] = { 0.f, 70.f, 85.f, 100.f, -1.f, 55.f, 70.f };
static float g_hud_mid[2] = { 0.18f, 0.31f };   /* v60: the middle of the picture (half width, half height, as shares of the picture) where the HUD stays in the game picture in mode 6 */   /* degrees wide; -1 = full size, in place (flat) */
static const float g_hud_dist = 2.0f;      /* v44: how far away the HUD layer floats (m) */
static float hud_midx(float asp) { float m = g_hud_mid[0] * (16.f / 9.f) / (asp > 0.5f ? asp : 16.f / 9.f); return m > 0.45f ? 0.45f : m; }   /* v62: the middle keeps its width in degrees when the picture has another shape (0.18 is for 16:9) */
static const char *hud_name(LONG h, char *tmp) { h %= 7; if (h == 6) return "LINED UP (middle of the HUD at true size, each piece flat at the depth of what is behind it; the rest small and flat, 70 deg wide)"; if (!h) return "OFF (HUD stays in the game picture, as in v43)"; if (g_hud_wdeg[h] < 0.f) return "full size, in place (flat, out of the 3D)";
    sprintf(tmp, "%.0f deg wide in the headset%s", (double)g_hud_wdeg[h], h == 1 ? " (default)" : ""); return tmp; }
static volatile LONG g_fovlock = 1;       /* v17: the published camera frame's FOV (+0x50, degrees tall) set to fill the headset */
static volatile float g_lockfov;           /* degrees, from the headset's tangents (0 until SteamVR answers) */
static volatile float g_lockfov_full;      /* v22: the headset's own full view, tall (no overscan) */
static volatile LONG g_overscan = 3;
/* v25 head aiming: camLookAroundHelper::Update (game +0xe4e3d0, the function LarpCity's mouse camera hooks) scales the
   frame's look delta at +0xe4e528 ([rsi] x = heading, y = pitch, radians, + = left / up; [rsi+0x30] the scale), then
   reads [rsi+0x3c0] (input active: above a threshold the auto-centre timers reset). Same place as VIVR's PS5 hook. */
#define RVA_LOOKSITE 0xe4e528u
static volatile LONG g_headaim = 1;        /* numpad 2: head yaw/pitch go into the game's look input (aim follows the head);
                                               v28: 1 = first person only (default), 2 = every camera, 0 = off */
static volatile float g_pk = 1.f;          /* v30: game pitch change per degree of pitch look input (learned) */
static volatile float g_pu; static volatile LONG64 g_pu_tag = -2;   /* v30: pitch look input this frame (deg) and its frame */
static volatile double g_ad_y, g_ad_p, g_ad_ys, g_ad_ps, g_ad_max, g_ad_gp, g_ad_hp; static volatile LONG64 g_ad_n;   /* v30: aim vs view */
static volatile float g_cam_near = 0.05f;  /* v28: near plane of the last published camera frame (+0x54) */
static volatile LONG g_fp = 1;              /* first person now (v29: from which camera type runs the look input) */
static volatile LONG g_cls = -1;            /* v29: camera type of the last look input: 0 = A (game +0x3220c70), 1 = B (+0x420a0e0), 2 = unknown */
static volatile LONG g_fp_cls = 1;          /* v29: which camera type is first person before v31 has measured it (guess B) */
volatile LONG g_lookcls = 2;                /* v31: set by the stubs at the two game calls of the look function (0 = A, 1 = B) */
static volatile LONG g_cls_tp[3] = { -1, -1, -1 };   /* v31: per camera type: 1 = third person (orbits), 0 = first person, -1 = not measured */
static volatile float g_cls_R[3];           /* v31: measured orbit radius per camera type (m) */
static volatile LONG g_fp_prof = -1;        /* v32: first person from the camera's depth-of-field profile (+0x60: 0.2 first, 1.5 third), -1 = none yet */
static volatile float g_prof60;
static volatile LONG64 g_cc[3][2];          /* look calls by camera type (A, B, unknown) and first/third person */
/* numpad 2: 1 = first person only (default), 2 = every camera, 0 = off */
static volatile LONG g_cabw;               /* v51: first person in a vehicle with a weapon out (+70 55 in the cab block; 42 unarmed): head aiming as on foot */
static volatile float g_pkw = 1.f;         /* v51: game pitch change per degree of pitch look input there (learned apart) */
static volatile double g_cw_y, g_cw_p, g_cw_max, g_cw_in, g_cw_ms; static volatile LONG64 g_cw_n;
static volatile LONG g_domeye = 1;         /* v51: numpad 9: while aiming on foot in 3D, this eye sees the game's own picture (1 right, 2 left, 0 off) */
static float g_dom_sh; static volatile LONG64 g_dom_n;
static int head_aim_now(void) { return !g_screen && (g_headaim == 2 || (g_headaim == 1 && (g_fp || g_cabw))); }
static volatile LONG g_noautoc = 1;        /* look input held active while VR runs: the game's own auto-centre stays off */
static volatile double g_aim_S;            /* degrees of head yaw put into the game's heading so far */
static volatile double g_aim_Sprev;
static SRWLOCK g_aim_lock = SRWLOCK_INIT;   /* v26: recentre and the look hook change the head yaw base and S together */        /* g_aim_S at the previous published-frame set */
static volatile float g_game_pitch = 0.f; static volatile LONG g_game_pitch_ok;   /* v26: the game camera's pitch, last published frame */
static volatile LONG g_aim_lag;            /* 0: the published frame already holds this frame's look delta, 1: one frame later */
static volatile LONG64 g_look_calls, g_look_frames;
static volatile LONG g_sharp = 4;          /* v24: headset sharpening 0..4 (x0.25), numpad 8 cycles */       /* v22: degrees drawn past the headset's edge on every side, for edge fill */
static volatile LONG g_lens = 0;           /* v50: numpad 9: 1 = the game's lens gets the headset's shape (every pixel of the picture in view), 0 = the game's own shape */
static volatile float g_lens_asp;          /* v50: the headset's shape, wide per tall, both eyes together (0 until SteamVR gave the eyes' angles) */
static volatile LONG64 g_persp_calls, g_persp_over, g_persp_169;
static volatile LONG g_edgefill = 1;       /* v22: re-aim the picture to the newest head pose every headset refresh (numpad 9) */
static volatile LONG g_fovstep;            /* v22: numpad 7: 0 full+overscan, 1 full, 2 95, 3 85, 4 the game's own */
static volatile LONG g_doftest = 3;        /* v19: depth of field off by default (test C: +0x7c/+0x80, 10/30 m, pushed to 5/10 km); numpad / on/off */
static volatile LONG g_pubsnap;            /* ask the setter hook to log the frame block once */
static volatile LONG g_early = 1;   /* 1 = turn the game's published camera frame (shadows, detail follow); 0 = turn only the drawn view (v8/v9) */
static void **g_vrsys, **g_vrcomp;
static float g_head_abs[12]; static volatile LONG g_head_abs_ok;
static volatile float g_pred_s = 0.040f;   /* v23: head pose prediction for the game camera, seconds, learned from the re-aims */
static volatile LONG g_pred_on = 1;        /* v23: head prediction (v45: always on, numpad 0 is the leaning mode now) */
/* v45: first person inside a vehicle (the cab view) and leaning. Run 44: the cab camera carries the third-person profile
   (+60 1.5), so the stick's up/down was never locked there. Its signature (v46): camera type B, +60 1.5,
   +70 42 or more, the game's own FOV 42.95, near 0.05, +40 0.5. In the cab the stick's up/down is
   cancelled and the game camera's pitch pulled level; the head looks around on top (as in third person).
   Leaning: the head's position since the recentre moves the published camera position (as the AER eye shift did, run 37:
   the game's own camera does not follow it), in vehicles and with a weapon out in first person (+70 above 45 in the
   first-person block: 18 unarmed, 55 weapon out, 65 aiming in run 44), or always in first person, or off (numpad 0) */
static volatile LONG g_cab, g_cab_lock;    /* cab view now; the stick lock is working this frame */
static volatile LONG g_weap;               /* first person with a weapon out */
static volatile LONG g_phone;              /* v47: first person with the phone up (+70 50, the game's FOV 51.0; a weapon out: +70 55 at FOV 54.02) */
static volatile LONG g_lean = 1;           /* numpad 0: 1 = vehicles and weapon out (default), 2 = vehicles only, 3 = always in first person, 0 = off; the phone leans in 1-3 (the tester: leave that).
                                              v48 (the tester): on foot NO leaning while aiming (hip aim or sights); v49 (the tester): while aiming, in and out only (along the aim line) */
static volatile float g_gfov_raw; static volatile LONG g_sights; static volatile LONG64 g_sights_n, g_hipaim_n;   /* v54: the game's own view angle before the lock; down the sights (not hip aim) */
static volatile LONG g_aimcam;             /* v48: aiming on foot in first person now (fr[25] goes 1 -> 0: hip aim FOV 40, sights FOV 33, scopes) */
static const float g_lean_leash = 0.5f;    /* metres of free head movement; past it the centre slides along (no snap) */
static float g_lean_ref[3]; static volatile LONG g_lean_ref_ok, g_lean_recentre = 1;
static volatile float g_lean_w;            /* 0..1: how much of the head's movement is in the camera now (glides) */
static volatile float g_pkc = 1.f;         /* game pitch change per degree of pitch look input in the cab (learned) */
static volatile LONG64 g_cab_n, g_lean_n, g_lean_slides; static volatile double g_cab_ps, g_cab_ss, g_cab_us, g_lean_s; static volatile float g_lean_max;
static const char *lean_name(LONG m) { return m == 1 ? "in vehicles and with a weapon out; while aiming in and out only (default)" : m == 2 ? "in vehicles only" : m == 3 ? "ALWAYS in first person; while aiming in and out only" : "OFF"; }
static void ring_put(const float *turned);
static void ring_put_m(const float *turned, const float *m, int eye);
/* ---- v11: PSVR2 / any SteamVR headset through OpenVR (v12: as the scene app, so frames can be submitted) ---- */
typedef struct { float m[3][4]; float vel[3], avel[3]; int32_t result; uint8_t valid, connected; uint8_t pad[2]; } ovr_pose_t;
typedef void (*ovr_getposes_t)(int32_t origin, float predict, ovr_pose_t *poses, uint32_t count);
static volatile LONG g_head_on = 1, g_head_ok, g_recentre = 1;
static volatile float g_head_yaw, g_head_pitch, g_head_roll, g_head_yaw0;
static float g_roll_now;
/* v19: VR sessions. numpad + stops / starts VR (game runs flat while stopped); if SteamVR closes or crashes the mod
   notices (the VR thread's wait fails or stops waiting) and reconnects when SteamVR is back. */
static volatile LONG g_vr_live, g_vr_want = 1, g_vr_restart, g_vr_idle = 1;
/* ---- v68: the PS VR2 Sense controllers ----
   Step 1 of motion controls. SteamVR's plain controller state (IVRSystem_022 slot 33) is read on the head thread and
   handed to the game as one more gamepad: a virtual joystick made in the SDL3.dll the runner already uses for pads
   (the runner opens every SDL gamepad and merges them, so the Xbox pad keeps working beside it).
   What the PS VR2 driver gives through this interface (its legacy_binding_playstation_vr2_sense_controller.json):
   axis 0 = stick (press = button 32), axis 1 = L2 / R2 (press 33), axis 2 = L1 / R1 (press 34, also "grip" = 2),
   button 7 = Square (left) / Cross (right), button 1 = Triangle (left) / Circle (right). Options, Create and the
   PS buttons are NOT passed on, so: both sticks held in = a second layer (right stick = D-pad, Cross = Menu,
   Square = View, Circle held = recentre). */
typedef struct { uint32_t packet; uint32_t pad; uint64_t pressed, touched; float ax[5][2]; } ovr_cstate_t;   /* 64 bytes on Windows */
static volatile LONG g_sense = 1;                 /* Ctrl+F11: the Sense controllers act as a gamepad and are drawn */
static volatile LONG g_hm_on = 1;                 /* Shift+F11: the hand markers */
static volatile LONG g_hand_idx[2] = { -1, -1 };  /* SteamVR device numbers of the left and right controller */
static volatile LONG64 g_sense_feeds, g_sense_states, g_hm_draws;
static volatile LONG g_sp_lo, g_sp_hi;            /* rumble the game asked of the virtual pad */
static struct {
    int state;                 /* 0 = not made yet, 1 = ready, -1 = given up */
    int tries; uint64_t initms;
    void *joy; uint32_t id;
    uint8_t (*setaxis)(void *, int, int16_t);
    uint8_t (*setbtn)(void *, int, int);
    int16_t ax[6]; uint8_t bt[15]; int have;
} SP;
static uint8_t sp_rumble_cb(void *ud, uint16_t lo, uint16_t hi) { (void)ud; g_sp_lo = lo; g_sp_hi = hi; return 1; }
static void sp_try(void) {   /* head thread, once a second until the pad exists */
    HMODULE m = GetModuleHandleA("SDL3.dll");
    SP.tries++;
    if (!m) { if (SP.tries == 30) logf_("Sense controllers: the runner has no SDL3.dll loaded after 30 s (pads come another way): no virtual gamepad yet, still looking"); return; }
    uint32_t (*wasinit)(uint32_t) = (uint32_t (*)(uint32_t))GetProcAddress(m, "SDL_WasInit");
    if (!wasinit || !(wasinit(0x2000) & 0x2000)) return;   /* SDL_INIT_GAMEPAD: the runner's pad thread has not started SDL yet */
    uint64_t now = GetTickCount64(); if (!SP.initms) { SP.initms = now; return; } if (now - SP.initms < 2000) return;
    uint32_t (*attach)(const void *) = (uint32_t (*)(const void *))GetProcAddress(m, "SDL_AttachVirtualJoystick");
    void *(*open)(uint32_t) = (void *(*)(uint32_t))GetProcAddress(m, "SDL_OpenJoystick");
    const char *(*geterr)(void) = (const char *(*)(void))GetProcAddress(m, "SDL_GetError");
    int (*getver)(void) = (int (*)(void))GetProcAddress(m, "SDL_GetVersion");
    SP.setaxis = (uint8_t (*)(void *, int, int16_t))GetProcAddress(m, "SDL_SetJoystickVirtualAxis");
    SP.setbtn = (uint8_t (*)(void *, int, int))GetProcAddress(m, "SDL_SetJoystickVirtualButton");
    if (!attach || !open || !SP.setaxis || !SP.setbtn) { logf_("Sense controllers: this SDL3.dll has no virtual joystick functions: no virtual gamepad (buttons stay off)"); SP.state = -1; return; }
    /* SDL_VirtualJoystickDesc (136 bytes in SDL 3.2-3.4). A zeroed 256-byte block with version 256 also fits a later, longer one */
    static uint64_t desc8[32]; uint8_t *d = (uint8_t *)desc8; memset(d, 0, 256);
    *(uint32_t *)(d + 0) = 256;            /* version */
    *(uint16_t *)(d + 4) = 1;              /* type: SDL_JOYSTICK_TYPE_GAMEPAD */
    *(uint16_t *)(d + 8) = 0x1209;         /* vendor (not Sony's: the runner tells SDL to ignore those) */
    *(uint16_t *)(d + 10) = 0x5652;        /* product */
    *(uint16_t *)(d + 12) = 6;             /* axes: left x y, right x y, left trigger, right trigger */
    *(uint16_t *)(d + 14) = 15;            /* buttons: SDL_GamepadButton 0..14 */
    *(uint32_t *)(d + 28) = 0x7fff;        /* button mask */
    *(uint32_t *)(d + 32) = 0x3f;          /* axis mask */
    *(const char **)(d + 40) = "VR hand controllers";
    *(void **)(d + 88) = (void *)sp_rumble_cb;
    uint32_t id = attach(d);
    if (!id) { logf_("Sense controllers: SDL refused the virtual gamepad (%s): buttons stay off", geterr ? geterr() : "?"); SP.state = -1; return; }
    void *joy = open(id);
    if (!joy) { logf_("Sense controllers: SDL made the virtual gamepad but did not open it (%s): buttons stay off", geterr ? geterr() : "?"); SP.state = -1; return; }
    SP.id = id; SP.joy = joy; SP.have = 0; MemoryBarrier(); SP.state = 1;
    int v = getver ? getver() : 0;
    logf_("Sense controllers: virtual gamepad \"VR hand controllers\" made in the runner's SDL %d.%d.%d (id %u). The launcher's game.log should say \"host pads: connected: VR hand controllers\"",
          v / 1000000, (v / 1000) % 1000, v % 1000, id);
}
static void sp_send(const int16_t *ax, const uint8_t *bt) {
    if (SP.state != 1) return;
    for (int i = 0; i < 6; i++) if (!SP.have || ax[i] != SP.ax[i]) { SP.setaxis(SP.joy, i, ax[i]); SP.ax[i] = ax[i]; }
    for (int i = 0; i < 15; i++) if (!SP.have || bt[i] != SP.bt[i]) { SP.setbtn(SP.joy, i, bt[i]); SP.bt[i] = bt[i]; }
    SP.have = 1; InterlockedIncrement64(&g_sense_feeds);
}
static void sense_idle(void) {   /* sticks to the middle, triggers and buttons released */
    int16_t ax[6] = { 0, 0, 0, 0, -32768, -32768 }; uint8_t bt[15]; memset(bt, 0, sizeof bt);
    if (SP.state == 1 && SP.have) sp_send(ax, bt);
}
static int16_t sense_s16(float v) { if (v > 1.f) v = 1.f; if (v < -1.f) v = -1.f; return (int16_t)lrintf(v * 32767.f); }
static int16_t sense_trig(float v) { if (v > 1.f) v = 1.f; if (v < 0.f) v = 0.f; return (int16_t)(lrintf(v * 65535.f) - 32768); }
/* a stick click reaches the game 120 ms late (or as a short press when let go sooner), so pressing both sticks in
   for the second layer does not also send two stray clicks */
static int sense_click(int h, int down, int shift, uint64_t now) {
    static uint64_t t0[2], pulse[2]; static int was[2], used[2];
    if (down && !was[h]) { t0[h] = now; used[h] = 0; }
    if (shift) used[0] = used[1] = 1;
    if (!down && was[h] && !used[h] && now - t0[h] < 120) pulse[h] = now + 80;
    was[h] = down;
    if (shift) { pulse[h] = 0; return 0; }
    return (down && !used[h] && now - t0[h] >= 120) || now < pulse[h];
}
static void sense_describe(void **fn, int h, LONG ix) {
    if (ix < 0) { logf_("Sense controllers: %s hand: SteamVR has no controller for it now", h ? "right" : "left"); return; }
    typedef uint32_t (*gstr_t)(uint32_t, int32_t, char *, uint32_t, int32_t *);
    typedef int32_t (*gi32_t)(uint32_t, int32_t, int32_t *);
    typedef uint64_t (*gu64_t)(uint32_t, int32_t, int32_t *);
    char type[96] = "", model[96] = "", rm[128] = "", sys[64] = ""; int32_t e = 0;
    ((gstr_t)fn[27])((uint32_t)ix, 7000, type, sizeof type, &e);    /* Prop_ControllerType_String */
    ((gstr_t)fn[27])((uint32_t)ix, 1001, model, sizeof model, &e);  /* Prop_ModelNumber_String */
    ((gstr_t)fn[27])((uint32_t)ix, 1003, rm, sizeof rm, &e);        /* Prop_RenderModelName_String */
    ((gstr_t)fn[27])((uint32_t)ix, 1000, sys, sizeof sys, &e);      /* Prop_TrackingSystemName_String */
    int32_t at[5]; for (int i = 0; i < 5; i++) at[i] = ((gi32_t)fn[23])((uint32_t)ix, 3002 + i, &e);   /* Prop_Axis0Type_Int32.. (1 trackpad, 2 joystick, 3 trigger) */
    uint64_t sup = ((gu64_t)fn[24])((uint32_t)ix, 3001, &e);        /* Prop_SupportedButtons_Uint64 */
    logf_("Sense controllers: %s hand = SteamVR device %ld: type \"%s\", model \"%s\", picture \"%s\", tracking \"%s\", axis kinds %d %d %d %d %d, buttons it can send 0x%llx",
          h ? "right" : "left", (long)ix, type, model, rm, sys, at[0], at[1], at[2], at[3], at[4], (unsigned long long)sup);
}
static int game_has_focus(void);
/* ---- v69: every Sense button, through SteamVR's action system ----
   v68 read SteamVR's plain controller state, which the PS VR2 driver fills with the sticks, L2 / R2, L1 / R1 and the four
   face buttons only. Options, Create and the two PS buttons exist only in SteamVR's action system (IVRInput): the app
   hands SteamVR a list of its actions and a default binding for the controller type "playstation_vr2_sense", then reads
   the actions. Both files are written beside the DLL at every start. Once an action list is set, the plain state stops
   answering for this session, so: if the list is refused the v68 way stays in use; if it is taken but nothing comes
   through for 10 s, the SteamVR session is closed and opened again without it (v68 way). The file
   vrprobe-legacyinput.txt beside the DLL keeps to the v68 way from the start.
   Layout: sticks, L2 / R2, L1 / R1 = LB / RB, Cross Circle Square Triangle = A B X Y, stick clicks = L3 / R3,
   Options = Menu (pause), Create tapped = View, Create HELD + right stick = D-pad,
   left PS short press = recentre, right PS short press = F7 (the runner's first-person switch). */
enum { A_LSTICK, A_RSTICK, A_L2, A_R2, A_L1, A_R1, A_L3, A_R3, A_CROSS, A_CIRCLE, A_SQUARE, A_TRIANGLE, A_OPTIONS, A_CREATE, A_LPS, A_RPS,
       A_TIPL, A_TIPR, A_AIML, A_AIMR, A_HAPL, A_HAPR, A_N };
static const struct { const char *name, *type, *req, *label, *path, *mode, *input; } g_ai_def[A_N] = {
    { "lstick",       "vector2",   "suggested", "Left stick",                 "/user/hand/left/input/left_stick",   "joystick", "position" },
    { "rstick",       "vector2",   "suggested", "Right stick",                "/user/hand/right/input/right_stick", "joystick", "position" },
    { "l2",           "vector1",   "suggested", "L2 (left trigger)",          "/user/hand/left/input/l2",           "trigger",  "pull" },
    { "r2",           "vector1",   "suggested", "R2 (right trigger)",         "/user/hand/right/input/r2",          "trigger",  "pull" },
    { "l1",           "vector1",   "suggested", "L1 (left bumper)",           "/user/hand/left/input/l1",           "trigger",  "pull" },
    { "r1",           "vector1",   "suggested", "R1 (right bumper)",          "/user/hand/right/input/r1",          "trigger",  "pull" },
    { "l3",           "boolean",   "suggested", "Left stick click",           "/user/hand/left/input/left_stick",   "button",   "click" },
    { "r3",           "boolean",   "suggested", "Right stick click",          "/user/hand/right/input/right_stick", "button",   "click" },
    { "cross",        "boolean",   "suggested", "Cross (A)",                  "/user/hand/right/input/cross",       "button",   "click" },
    { "circle",       "boolean",   "suggested", "Circle (B)",                 "/user/hand/right/input/circle",      "button",   "click" },
    { "square",       "boolean",   "suggested", "Square (X)",                 "/user/hand/left/input/square",       "button",   "click" },
    { "triangle",     "boolean",   "suggested", "Triangle (Y)",               "/user/hand/left/input/triangle",     "button",   "click" },
    { "options",      "boolean",   "suggested", "Options (pause menu)",       "/user/hand/right/input/options",     "button",   "click" },
    { "create",       "boolean",   "suggested", "Create (view; held: D-pad on the right stick)", "/user/hand/left/input/create", "button", "click" },
    { "lps",          "boolean",   "optional",  "Left PS, short press (recentre)",      "/user/hand/left/input/left_ps",   "button", "click" },
    { "rps",          "boolean",   "optional",  "Right PS, short press (first person)", "/user/hand/right/input/right_ps", "button", "click" },
    { "tip_left",     "pose",      "optional",  "Left hand, tip pose",        "/user/hand/left/pose/tip",           0, 0 },
    { "tip_right",    "pose",      "optional",  "Right hand, tip pose",       "/user/hand/right/pose/tip",          0, 0 },
    { "aim_left",     "pose",      "optional",  "Left hand, aim pose",        "/user/hand/left/pose/openxr_aim",    0, 0 },
    { "aim_right",    "pose",      "optional",  "Right hand, aim pose",       "/user/hand/right/pose/openxr_aim",   0, 0 },
    { "haptic_left",  "vibration", "optional",  "Left hand rumble",           "/user/hand/left/output/haptic",      0, 0 },
    { "haptic_right", "vibration", "optional",  "Right hand rumble",          "/user/hand/right/output/haptic",     0, 0 },
};
#define AI_SET "/actions/gta"
static void ai_name(int i, char *out, size_t n) { snprintf(out, n, AI_SET "/%s/%s", i >= A_HAPL ? "out" : "in", g_ai_def[i].name); }
/* the two files: the action list and the default binding for the Sense controllers. Returns 0 when both were written */
static int ai_write_files(const char *manifest, const char *binding, const char *binding_name) {
    char nm[96]; FILE *f = fopen(manifest, "wb"); if (!f) return 1;
    fprintf(f, "{\n \"default_bindings\": [\n  { \"controller_type\": \"playstation_vr2_sense\", \"binding_url\": \"%s\" }\n ],\n \"actions\": [\n", binding_name);
    for (int i = 0; i < A_N; i++) { ai_name(i, nm, sizeof nm);
        fprintf(f, "  { \"name\": \"%s\", \"type\": \"%s\", \"requirement\": \"%s\" }%s\n", nm, g_ai_def[i].type, g_ai_def[i].req, i + 1 < A_N ? "," : ""); }
    fprintf(f, " ],\n \"action_sets\": [\n  { \"name\": \"" AI_SET "\", \"usage\": \"leftright\" }\n ],\n \"localization\": [\n  {\n   \"language_tag\": \"en_US\",\n   \"" AI_SET "\": \"Game controls (VR mod)\"");
    for (int i = 0; i < A_N; i++) { ai_name(i, nm, sizeof nm); fprintf(f, ",\n   \"%s\": \"%s\"", nm, g_ai_def[i].label); }
    fprintf(f, "\n  }\n ]\n}\n");
    int bad = ferror(f); if (fclose(f)) bad = 1; if (bad) return 1;
    f = fopen(binding, "wb"); if (!f) return 2;
    fprintf(f, "{\n \"action_manifest_version\": 0,\n \"alias_info\": {},\n \"bindings\": {\n  \"" AI_SET "\": {\n   \"haptics\": [\n");
    for (int i = A_HAPL; i <= A_HAPR; i++) { ai_name(i, nm, sizeof nm); fprintf(f, "    { \"output\": \"%s\", \"path\": \"%s\" }%s\n", nm, g_ai_def[i].path, i < A_HAPR ? "," : ""); }
    fprintf(f, "   ],\n   \"poses\": [\n");
    for (int i = A_TIPL; i <= A_AIMR; i++) { ai_name(i, nm, sizeof nm); fprintf(f, "    { \"output\": \"%s\", \"path\": \"%s\" }%s\n", nm, g_ai_def[i].path, i < A_AIMR ? "," : ""); }
    fprintf(f, "   ],\n   \"sources\": [\n");
    for (int i = 0; i < A_TIPL; i++) { ai_name(i, nm, sizeof nm);
        fprintf(f, "    { \"inputs\": { \"%s\": { \"output\": \"%s\" } }, \"mode\": \"%s\", \"path\": \"%s\" }%s\n", g_ai_def[i].input, nm, g_ai_def[i].mode, g_ai_def[i].path, i + 1 < A_TIPL ? "," : ""); }
    fprintf(f, "   ]\n  }\n },\n \"category\": \"steamvr_input\",\n \"controller_type\": \"playstation_vr2_sense\",\n"
               " \"description\": \"Written by the VR mod at every start: the Sense controllers as the game's gamepad. Changes made here are overwritten; use SteamVR's own binding screen to change buttons.\",\n"
               " \"name\": \"VR mod: Sense controllers as a gamepad\",\n \"options\": {},\n \"simulated_actions\": []\n}\n");
    bad = ferror(f); if (fclose(f)) bad = 1; return bad ? 2 : 0;
}
typedef struct { uint8_t active; uint8_t p0[7]; uint64_t origin; uint8_t state, changed; uint8_t p1[2]; float t; } ovr_dig_t;        /* InputDigitalActionData_t, 24 bytes */
typedef struct { uint8_t active; uint8_t p0[7]; uint64_t origin; float x, y, z, dx, dy, dz, t; uint32_t p1; } ovr_ana_t;             /* InputAnalogActionData_t, 48 bytes */
typedef struct { uint8_t active; uint8_t p0[7]; uint64_t origin; ovr_pose_t pose; } ovr_posedata_t;                                   /* InputPoseActionData_t, 96 bytes */
typedef struct { uint64_t set, restricted, secondary; uint32_t pad; int32_t prio; } ovr_aset_t;                                       /* VRActiveActionSet_t, 32 bytes */
typedef char ai_sz_dig[sizeof(ovr_dig_t) == 24 ? 1 : -1];
typedef char ai_sz_ana[sizeof(ovr_ana_t) == 48 ? 1 : -1];
typedef char ai_sz_pose[sizeof(ovr_posedata_t) == 96 ? 1 : -1];
typedef char ai_sz_set[sizeof(ovr_aset_t) == 32 ? 1 : -1];
static struct {
    int state;                 /* 0 = not set up, 1 = the action system is in use, -1 = the v68 way (plain state) */
    void **fn; uint64_t set, a[A_N], hand[2];
    uint64_t deadms, lastms; int everactive, posedone[2];
    uint64_t f7up;
} AI;
static volatile LONG g_ai_legacy;      /* 1 = fall back asked (session restart under way), 2 = this and later sessions use the v68 way */
static volatile LONG64 g_ai_updates, g_ai_errors;
static const char *ai_errname(int e) {
    static const char *n[] = { "none", "name not found", "wrong type", "invalid handle", "invalid parameter", "no Steam", "max capacity reached", "IPC error", "no active action set",
        "invalid device", "invalid skeleton", "invalid bone count", "invalid compressed data", "no data", "buffer too small", "mismatched action manifest", "missing skeleton data",
        "invalid bone index", "invalid priority", "permission denied", "invalid render model" };
    return e >= 0 && e < (int)(sizeof n / sizeof n[0]) ? n[e] : "unknown error";
}
/* head thread, right after SteamVR connected and before anything else asks SteamVR for input */
static void ai_start(intptr_t (*getif)(const char *, int32_t *)) {
    memset(&AI, 0, sizeof AI); AI.state = -1;
    if (g_ai_legacy) { g_ai_legacy = 2; logf_("Sense buttons: this SteamVR session reads the controllers the v68 way (sticks, L2 / R2, L1 / R1, four face buttons; both sticks in = second layer)"); return; }
    char dir[MAX_PATH], man[MAX_PATH], bind[MAX_PATH], sw[MAX_PATH];
    strcpy(dir, g_logpath); char *sl = strrchr(dir, '\\'); if (sl) sl[1] = 0; else dir[0] = 0;
    snprintf(sw, sizeof sw, "%svrprobe-legacyinput.txt", dir);
    if (GetFileAttributesA(sw) != INVALID_FILE_ATTRIBUTES) { g_ai_legacy = 2; logf_("Sense buttons: the file vrprobe-legacyinput.txt is there: controllers are read the v68 way (no Options, Create or PS buttons)"); return; }
    int32_t e = 0; void **in = (void **)getif("FnTable:IVRInput_010", &e);
    if (e || !in) { logf_("Sense buttons: this SteamVR has no IVRInput_010 (error %d): controllers are read the v68 way", (int)e); return; }
    snprintf(man, sizeof man, "%svrprobe-actions.json", dir); snprintf(bind, sizeof bind, "%svrprobe-bindings-psvr2.json", dir);
    int w = ai_write_files(man, bind, "vrprobe-bindings-psvr2.json");
    if (w) { logf_("Sense buttons: could not write %s (error %d): controllers are read the v68 way", w == 1 ? man : bind, errno); return; }
    int r = ((int (*)(const char *))in[0])(man);   /* SetActionManifestPath */
    if (r) { logf_("Sense buttons: SteamVR refused the action list %s (error %d, %s): controllers are read the v68 way", man, r, ai_errname(r)); return; }
    r = ((int (*)(const char *, uint64_t *))in[1])(AI_SET, &AI.set);
    int bad = r != 0, firstbad = r; char nm[96];
    for (int i = 0; i < A_N; i++) { ai_name(i, nm, sizeof nm); r = ((int (*)(const char *, uint64_t *))in[2])(nm, &AI.a[i]); if (r && !bad) { bad = 1; firstbad = r; } }
    ((int (*)(const char *, uint64_t *))in[3])("/user/hand/left", &AI.hand[0]); ((int (*)(const char *, uint64_t *))in[3])("/user/hand/right", &AI.hand[1]);
    AI.fn = in; AI.lastms = GetTickCount64(); MemoryBarrier(); AI.state = 1;
    logf_("Sense buttons: SteamVR took the action list (%s; binding for the Sense controllers: vrprobe-bindings-psvr2.json)%s%s. Options, Create and the PS buttons are read from now on; "
          "if nothing comes through for 10 s the session is opened again the v68 way",
          man, bad ? "; a name lookup failed: " : "", bad ? ai_errname(firstbad) : "");
}
static void ai_f7(uint64_t now, int press) {   /* the runner reads F7 with GetAsyncKeyState while its window is in front */
    INPUT in; memset(&in, 0, sizeof in); in.type = INPUT_KEYBOARD; in.ki.wVk = VK_F7; in.ki.wScan = 0x41; in.ki.dwFlags = press ? 0 : KEYEVENTF_KEYUP;
    SendInput(1, &in, sizeof in);
    AI.f7up = press ? now + 110 : 0;
}
/* D-pad from a stick: one direction at a time (the stronger axis), on above 0.55, off below 0.35. Returns 0 none, 1 up, 2 down, 3 left, 4 right */
static int ai_dpad(float x, float y, int was) {
    float ax = fabsf(x), ay = fabsf(y), m = ax > ay ? ax : ay;
    if (m < 0.35f) return 0;
    if (m < 0.55f && !was) return 0;
    int d = ay >= ax ? (y > 0.f ? 1 : 2) : (x < 0.f ? 3 : 4);
    if (was && d != was) {   /* keep the old direction until the other axis clearly leads */
        float mine = was <= 2 ? ay : ax, other = was <= 2 ? ax : ay;
        int same_sign = was == 1 ? y > 0.f : was == 2 ? y < 0.f : was == 3 ? x < 0.f : x > 0.f;
        if (same_sign && mine >= 0.35f && other < mine * 1.3f) return was; }
    return d;
}
static void ai_pose_log(void **sysfn, const ovr_pose_t *p, int h) {   /* once per hand: where SteamVR's tip and aim poses sit against the plain device pose the markers use */
    LONG ix = g_hand_idx[h]; if (AI.posedone[h] || ix <= 0 || !p[ix].valid) return; (void)sysfn;
    ovr_posedata_t d[2]; memset(d, 0, sizeof d);
    typedef int (*gp_t)(uint64_t, int32_t, float, ovr_posedata_t *, uint32_t, uint64_t);
    int r0 = ((gp_t)AI.fn[7])(AI.a[A_TIPL + h], 1, g_pred_on ? g_pred_s : 0.f, &d[0], (uint32_t)sizeof d[0], 0);
    int r1 = ((gp_t)AI.fn[7])(AI.a[A_AIML + h], 1, g_pred_on ? g_pred_s : 0.f, &d[1], (uint32_t)sizeof d[1], 0);
    if ((r0 || !d[0].active || !d[0].pose.valid) && (r1 || !d[1].active || !d[1].pose.valid)) {
        static int said[2]; static uint64_t t0[2]; uint64_t now = GetTickCount64(); if (!t0[h]) t0[h] = now;
        if (!said[h] && now - t0[h] > 15000) { said[h] = 1; AI.posedone[h] = 1;
            logf_("Sense %s: SteamVR gives no tip or aim pose for this hand (errors %d %d, active %d %d): only the plain device pose is known", h ? "R" : "L", r0, r1, d[0].active, d[1].active); }
        return; }
    AI.posedone[h] = 1;
    const float *G = &p[ix].m[0][0];
    for (int k = 0; k < 2; k++) {
        int r = k ? r1 : r0; if (r || !d[k].active || !d[k].pose.valid) { logf_("Sense %s: SteamVR's %s pose is not there (error %d, active %d)", h ? "R" : "L", k ? "aim" : "tip", r, d[k].active); continue; }
        const float *T = &d[k].pose.m[0][0];
        float dv[3] = { T[3] - G[3], T[7] - G[7], T[11] - G[11] }, f[3] = { -T[2], -T[6], -T[10] }, u[3] = { T[1], T[5], T[9] }, o[3], ff[3], uu[3];
        for (int c = 0; c < 3; c++) { o[c] = G[c] * dv[0] + G[4 + c] * dv[1] + G[8 + c] * dv[2]; ff[c] = G[c] * f[0] + G[4 + c] * f[1] + G[8 + c] * f[2]; uu[c] = G[c] * u[0] + G[4 + c] * u[1] + G[8 + c] * u[2]; }
        logf_("Sense %s: SteamVR's %s pose sits %.1f %.1f %.1f cm from the plain device pose (the marker ball), in the controller's own axes (x right, y up, z back); it points (-Z) %.3f %.3f %.3f and its up (+Y) is %.3f %.3f %.3f there. The marker's dotted line is 0 0 -1",
              h ? "R" : "L", k ? "aim" : "tip", o[0] * 100.f, o[1] * 100.f, o[2] * 100.f, ff[0], ff[1], ff[2], uu[0], uu[1], uu[2]); }
}
/* head thread, in place of the plain-state reading while AI.state == 1 */
static void ai_tick(void **sysfn, const ovr_pose_t *p, uint64_t now) {
    ovr_aset_t as; memset(&as, 0, sizeof as); as.set = AI.set;
    int r = ((int (*)(ovr_aset_t *, uint32_t, uint32_t))AI.fn[4])(&as, (uint32_t)sizeof as, 1);   /* UpdateActionState */
    InterlockedIncrement64(&g_ai_updates); InterlockedIncrement64(&g_sense_states);
    { static int lastr = -1; static LONG nl; if (r != lastr && nl < 40) { nl++; logf_("Sense buttons: SteamVR's action update %s (error %d, %s)", r ? "FAILS" : "works", r, ai_errname(r)); } lastr = r; }
    if (r) InterlockedIncrement64(&g_ai_errors);
    ovr_dig_t dg[A_N]; ovr_ana_t an[A_N]; memset(dg, 0, sizeof dg); memset(an, 0, sizeof an);
    int b[A_N]; memset(b, 0, sizeof b); uint32_t actmask = 0;
    if (!r) for (int i = 0; i < A_TIPL; i++) {
        int e;
        if (g_ai_def[i].type[0] == 'b') { e = ((int (*)(uint64_t, ovr_dig_t *, uint32_t, uint64_t))AI.fn[5])(AI.a[i], &dg[i], (uint32_t)sizeof dg[i], 0);
            if (e) memset(&dg[i], 0, sizeof dg[i]); b[i] = dg[i].active && dg[i].state; if (dg[i].active) actmask |= 1u << i; }
        else { e = ((int (*)(uint64_t, ovr_ana_t *, uint32_t, uint64_t))AI.fn[6])(AI.a[i], &an[i], (uint32_t)sizeof an[i], 0);
            if (e || !an[i].active) memset(&an[i], 0, sizeof an[i]); if (an[i].active) actmask |= 1u << i; }
        if (e) { static LONG nl; if (nl < 24) { nl++; logf_("Sense buttons: reading \"%s\" fails (error %d, %s)", g_ai_def[i].name, e, ai_errname(e)); } } }
    b[A_L1] = an[A_L1].x > 0.5f; b[A_R1] = an[A_R1].x > 0.5f;
    int avail = ((uint8_t (*)(void))sysfn[38])() != 0;   /* IsInputAvailable: false while the dashboard has the controllers */
    {   /* nothing coming through? (a binding SteamVR did not take) */
        uint64_t dt = now - AI.lastms; AI.lastms = now; if (dt > 50) dt = 50;
        if (actmask & 3u) { AI.everactive = 1; AI.deadms = 0; }
        else if (!AI.everactive && avail && g_hand_idx[0] > 0 && g_hand_idx[1] > 0) AI.deadms += dt;
        if (!AI.everactive && AI.deadms > 10000) {
            logf_("Sense buttons: SteamVR took the action list but no stick came through for 10 s with both controllers on (action update error %d; actions bound 0x%x): going back to the v68 way; this closes and reopens the SteamVR session (the headset picture stops for a few seconds)", r, actmask);
            sense_idle(); AI.state = -1; g_ai_legacy = 1; g_vr_restart = 1; return; }
    }
    {   /* the log: every change of what is pressed or bound; sticks and triggers when they move a lot (4 lines a second at most) */
        static uint32_t lb = ~0u, lact = ~0u; static float la[8]; static uint64_t lms; static LONG nl; static int lavail = -1;
        uint32_t bm = 0; for (int i = 0; i < A_TIPL; i++) if (b[i]) bm |= 1u << i;
        float a[8] = { an[A_LSTICK].x, an[A_LSTICK].y, an[A_RSTICK].x, an[A_RSTICK].y, an[A_L2].x, an[A_R2].x, an[A_L1].x, an[A_R1].x }, big = 0.f;
        for (int i = 0; i < 8; i++) { float d = fabsf(a[i] - la[i]); if (d > big) big = d; }
        if ((bm != lb || actmask != lact || avail != lavail || (big > 0.4f && now - lms > 250)) && nl < 6000) { nl++;
            char names[256]; names[0] = 0;
            for (int i = A_L1; i < A_TIPL; i++) if (b[i]) { if (names[0]) strcat(names, " "); strcat(names, g_ai_def[i].name); }
            logf_("Sense buttons: down [%s]; sticks L %.2f %.2f R %.2f %.2f; L2 %.2f R2 %.2f L1 %.2f R1 %.2f; actions SteamVR has bound 0x%04x of 0xffff%s",
                  names, a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], actmask, avail ? "" : "; SteamVR says input is NOT ours now (dashboard open?)");
            lb = bm; lact = actmask; lavail = avail; lms = now; for (int i = 0; i < 8; i++) la[i] = a[i]; }
    }
    for (int h = 0; h < 2; h++) ai_pose_log(sysfn, p, h);
    if (AI.f7up && now >= AI.f7up) ai_f7(now, 0);
    if (!g_sense) { sense_idle(); return; }
    /* the PS buttons: a short press, acted on when it is let go (a long hold is SteamVR's; when the dashboard takes the controllers the press is dropped) */
    {   static uint64_t t0[2]; static int was[2];
        for (int h = 0; h < 2; h++) { int dn = b[A_LPS + h];
            if (dn && !was[h]) t0[h] = now;
            if (!dn && was[h]) {
                int live = dg[A_LPS + h].active && avail, quick = now - t0[h] < 600;
                if (!live || !quick) logf_("Sense buttons: %s PS let go after %llu ms: nothing done (%s)", h ? "right" : "left", (unsigned long long)(now - t0[h]), !live ? "SteamVR had taken the controllers" : "held too long for a short press");
                else if (h == 0) { g_recentre = 1; logf_("Sense buttons: left PS short press: recentre"); }
                else if (!game_has_focus()) logf_("Sense buttons: right PS short press: F7 NOT sent, the game's window is not in front (click the game window once)");
                else { ai_f7(now, 1); logf_("Sense buttons: right PS short press: F7 sent (the runner's first-person switch)"); } }
            was[h] = dn; } }
    /* to the gamepad */
    int16_t ax[6]; uint8_t bt[15]; memset(bt, 0, sizeof bt);
    ax[0] = sense_s16(an[A_LSTICK].x); ax[1] = sense_s16(-an[A_LSTICK].y);
    ax[2] = sense_s16(an[A_RSTICK].x); ax[3] = sense_s16(-an[A_RSTICK].y);
    ax[4] = sense_trig(an[A_L2].x); ax[5] = sense_trig(an[A_R2].x);
    bt[0] = (uint8_t)b[A_CROSS]; bt[1] = (uint8_t)b[A_CIRCLE]; bt[2] = (uint8_t)b[A_SQUARE]; bt[3] = (uint8_t)b[A_TRIANGLE];
    bt[6] = (uint8_t)b[A_OPTIONS]; bt[7] = (uint8_t)b[A_L3]; bt[8] = (uint8_t)b[A_R3]; bt[9] = (uint8_t)b[A_L1]; bt[10] = (uint8_t)b[A_R1];
    {   /* Create: held = the right stick is the D-pad; tapped (under 0.4 s, stick not used) = View */
        static uint64_t t0, pulse; static int was, used, dir;
        int cr = b[A_CREATE];
        if (cr && !was) { t0 = now; used = 0; dir = 0; }
        if (cr) { int nd = ai_dpad(an[A_RSTICK].x, an[A_RSTICK].y, dir);
            if (nd != dir) { static LONG nl; if (nd && nl < 400) { nl++; logf_("Sense buttons: Create held + right stick: D-pad %s", nd == 1 ? "up" : nd == 2 ? "down" : nd == 3 ? "left" : "right"); } }
            dir = nd; if (dir) used = 1;
            bt[11] = dir == 1; bt[12] = dir == 2; bt[13] = dir == 3; bt[14] = dir == 4; ax[2] = ax[3] = 0; }
        else { dir = 0;
            if (was && !used && now - t0 < 400 && dg[A_CREATE].active) { pulse = now + 110; logf_("Sense buttons: Create tapped: View"); } }
        was = cr; bt[4] = now < pulse; }
    sp_send(ax, bt);
    {   /* rumble the game sends to the virtual pad -> both hands */
        LONG lo = g_sp_lo, hi = g_sp_hi, mx = lo > hi ? lo : hi;
        if (mx > 0) for (int h = 0; h < 2; h++)
            ((int (*)(uint64_t, float, float, float, float, uint64_t))AI.fn[21])(AI.a[A_HAPL + h], 0.f, 0.03f, lo >= hi ? 80.f : 200.f, (float)mx / 65535.f, 0); }
}
static void sense_tick(void **fn, const ovr_pose_t *p) {   /* head thread, every 2 ms while SteamVR is connected */
    static uint64_t lastrole, lasttry, lastst; uint64_t now = GetTickCount64();
    if (now - lastrole >= 1000) { lastrole = now;
        for (int h = 0; h < 2; h++) { uint32_t ix = ((uint32_t (*)(int32_t))fn[17])(h + 1);   /* GetTrackedDeviceIndexForControllerRole */
            LONG v = ix > 0 && ix < 64 ? (LONG)ix : -1;
            if (v != g_hand_idx[h]) { g_hand_idx[h] = v; sense_describe(fn, h, v); } } }
    if (!SP.state && now - lasttry >= 1000) { lasttry = now; sp_try(); }
    if (now - lastst < 4) return; lastst = now;
    if (AI.state == 1) { ai_tick(fn, p, now); return; }   /* v69: every button, through SteamVR's action system */
    ovr_cstate_t st[2]; int ok[2] = { 0, 0 }; memset(st, 0, sizeof st);
    for (int h = 0; h < 2; h++) { LONG ix = g_hand_idx[h];
        if (ix > 0) ok[h] = ((uint8_t (*)(uint32_t, ovr_cstate_t *, uint32_t))fn[33])((uint32_t)ix, &st[h], (uint32_t)sizeof st[h]) != 0;   /* GetControllerState */
        if (!ok[h]) memset(&st[h], 0, sizeof st[h]); }
    InterlockedIncrement64(&g_sense_states);
    {   /* the log: every change of the pressed / touched buttons, and the sticks and triggers when they move a lot (4 lines a second at most per hand) */
        static uint64_t lp[2], lt[2], lms[2]; static float la[2][6]; static int lok[2] = { -1, -1 }; static LONG nl;
        for (int h = 0; h < 2; h++) {
            float a[6] = { st[h].ax[0][0], st[h].ax[0][1], st[h].ax[1][0], st[h].ax[2][0], st[h].ax[3][0], st[h].ax[4][0] }, big = 0.f;
            for (int i = 0; i < 6; i++) { float d = fabsf(a[i] - la[h][i]); if (d > big) big = d; }
            int chg = st[h].pressed != lp[h] || ok[h] != lok[h], tch = st[h].touched != lt[h];
            if ((chg || ((tch || big > 0.4f) && now - lms[h] > 250)) && nl < 4000) { nl++;
                float hx = 0, hy = 0, hz = 0, fx = 0, fy = 0, fz = 0; int pv = 0; LONG ix = g_hand_idx[h];
                if (ix > 0 && p[ix].valid && p[0].valid) { pv = 1;   /* the hand seen from the head: where it is and where its -Z points, in the head's axes (x right, y up, z back) */
                    const float *H = &p[0].m[0][0], *G = &p[ix].m[0][0];
                    float d[3] = { G[3] - H[3], G[7] - H[7], G[11] - H[11] }, f[3] = { -G[2], -G[6], -G[10] };
                    hx = H[0]*d[0] + H[4]*d[1] + H[8]*d[2]; hy = H[1]*d[0] + H[5]*d[1] + H[9]*d[2]; hz = H[2]*d[0] + H[6]*d[1] + H[10]*d[2];
                    fx = H[0]*f[0] + H[4]*f[1] + H[8]*f[2]; fy = H[1]*f[0] + H[5]*f[1] + H[9]*f[2]; fz = H[2]*f[0] + H[6]*f[1] + H[10]*f[2]; }
                logf_("Sense %s: %s pressed 0x%llx touched 0x%llx stick %.2f %.2f trigger %.2f grip %.2f axes3-4 %.2f %.2f; hand %s at %.2f %.2f %.2f m from the head, pointing %.2f %.2f %.2f",
                      h ? "R" : "L", ok[h] ? "state" : "NO state,", (unsigned long long)st[h].pressed, (unsigned long long)st[h].touched, a[0], a[1], a[2], a[3], a[4], a[5],
                      pv ? "tracked" : "NOT tracked", hx, hy, hz, fx, fy, fz);
                lp[h] = st[h].pressed; lt[h] = st[h].touched; lok[h] = ok[h]; lms[h] = now; for (int i = 0; i < 6; i++) la[h][i] = a[i]; } }
    }
    if (!g_sense) { sense_idle(); return; }
    /* to the gamepad */
    const uint64_t B_MENU = 1ull << 1, B_GRIP = 1ull << 2, B_A = 1ull << 7, B_STICK = 1ull << 32, B_AX2 = 1ull << 34;
    int l3 = (st[0].pressed & B_STICK) != 0, r3 = (st[1].pressed & B_STICK) != 0, shift = l3 && r3;
    int16_t ax[6]; uint8_t bt[15]; memset(bt, 0, sizeof bt);
    ax[0] = sense_s16(st[0].ax[0][0]); ax[1] = sense_s16(-st[0].ax[0][1]);
    ax[2] = sense_s16(st[1].ax[0][0]); ax[3] = sense_s16(-st[1].ax[0][1]);
    ax[4] = sense_trig(st[0].ax[1][0]); ax[5] = sense_trig(st[1].ax[1][0]);
    bt[9] = (st[0].pressed & (B_GRIP | B_AX2)) != 0 || st[0].ax[2][0] > 0.6f;    /* L1 -> LB */
    bt[10] = (st[1].pressed & (B_GRIP | B_AX2)) != 0 || st[1].ax[2][0] > 0.6f;   /* R1 -> RB */
    bt[7] = (uint8_t)sense_click(0, l3, shift, now); bt[8] = (uint8_t)sense_click(1, r3, shift, now);
    int cross = (st[1].pressed & B_A) != 0, circle = (st[1].pressed & B_MENU) != 0, square = (st[0].pressed & B_A) != 0, triangle = (st[0].pressed & B_MENU) != 0;
    static uint64_t circ0; static int circdone;
    if (shift) {   /* second layer */
        float x = st[1].ax[0][0], y = st[1].ax[0][1];
        bt[11] = y > 0.5f; bt[12] = y < -0.5f; bt[13] = x < -0.5f; bt[14] = x > 0.5f; ax[2] = ax[3] = 0;
        bt[6] = (uint8_t)cross; bt[4] = (uint8_t)square; bt[3] = (uint8_t)triangle;
        if (circle) { if (!circ0) { circ0 = now; circdone = 0; }
            if (!circdone && now - circ0 >= 600) { circdone = 1; g_recentre = 1; logf_("Sense controllers: both sticks in + Circle held: recentre"); } }
        else circ0 = 0;
    } else { circ0 = 0;
        bt[0] = (uint8_t)cross; bt[1] = (uint8_t)circle; bt[2] = (uint8_t)square; bt[3] = (uint8_t)triangle; }
    sp_send(ax, bt);
    {   /* rumble the game sends to the virtual pad -> both controllers (SteamVR's plain pulse, one every 4 ms while it lasts) */
        LONG lo = g_sp_lo, hi = g_sp_hi, mx = lo > hi ? lo : hi;
        if (mx > 0) { unsigned short us = (unsigned short)(600 + (LONG64)mx * 3300 / 65535);
            for (int h = 0; h < 2; h++) if (g_hand_idx[h] > 0) ((void (*)(uint32_t, uint32_t, unsigned short))fn[35])((uint32_t)g_hand_idx[h], 0, us); } }
}
static DWORD WINAPI head_thread(LPVOID unused) {
    (void)unused;
    char path[MAX_PATH]; strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-openvr.bin");
    HMODULE ovr = LoadLibraryExA(path, 0, LOAD_WITH_ALTERED_SEARCH_PATH);
    if (!ovr) { logf_("head tracking off: could not load %s (error %lu)", path, GetLastError()); return 0; }
    typedef intptr_t (*init2_t)(int32_t *err, int32_t type, const char *startup);
    typedef intptr_t (*getif_t)(const char *ver, int32_t *err);
    typedef const char *(*errsym_t)(int32_t err);
    init2_t init2 = (init2_t)GetProcAddress(ovr, "VR_InitInternal2");
    getif_t getif = (getif_t)GetProcAddress(ovr, "VR_GetGenericInterface");
    errsym_t errsym = (errsym_t)GetProcAddress(ovr, "VR_GetVRInitErrorAsSymbol");
    void (*shutdown)(void) = (void (*)(void))GetProcAddress(ovr, "VR_ShutdownInternal");
    if (!init2 || !getif) { logf_("head tracking off: OpenVR library has no init export"); return 0; }
    for (int session = 1; ; session++) {
        while (!g_vr_want) Sleep(100);
        ovr_getposes_t getposes = 0;
        for (int tries = 0; g_vr_want; tries++) {
            int32_t err = 0;
            init2(&err, 1 /* VRApplication_Scene: we submit frames */, 0);
            if (!err) {
                void **fn = (void **)getif("FnTable:IVRSystem_022", &err);
                if (!err && fn) { getposes = (ovr_getposes_t)fn[11];   /* IVRSystem_022: slot 11 (ComputeDistortionSet came later, in 026) */
                    int32_t e2 = 0; void **co = (void **)getif("FnTable:IVRCompositor_028", &e2);
                    if (!e2 && co) g_vrcomp = co; else { g_vrcomp = 0; logf_("head tracking: no compositor (%s): headset output off", errsym ? errsym(e2) : "?"); }
                    g_vrsys = fn; break; }
                if (shutdown) shutdown();
            }
            if (tries % 12 == 0) logf_("head tracking: SteamVR not ready (%s); retrying every 5 s. Start SteamVR with the headset on.", errsym ? errsym(err) : "?");
            for (int w = 0; w < 50 && g_vr_want; w++) Sleep(100);
        }
        if (!getposes) continue;   /* stopped before it connected */
        ai_start(getif);   /* v69 */
        g_recentre = 1; MemoryBarrier(); g_vr_live = 1;
        logf_("head tracking: connected to SteamVR (session %d)", session);
        int lastvalid = -1;
        while (g_vr_want && !g_vr_restart) {
            ovr_pose_t p[64]; memset(p, 0, sizeof p);   /* v68: every device (the controllers' poses for the log) */
            getposes(1 /* standing */, g_pred_on ? g_pred_s : 0.f, p, 64);   /* v23: predicted to when it will be seen */
            int v = p[0].valid != 0;
            if (v != lastvalid) { logf_("head tracking: headset pose %s", v ? "valid" : "NOT valid (is the headset on and tracking?)"); lastvalid = v; }
            if (v) {
                float (*m)[4] = p[0].m;
                float fx = -m[0][2], fy = -m[1][2], fz = -m[2][2];      /* forward = -Z column, OpenVR +Y up */
                float yaw = atan2f(-fx, -fz) * 57.29578f;               /* left positive */
                float pitch = asinf(fy < -1 ? -1 : fy > 1 ? 1 : fy) * 57.29578f;
                float ry = m[1][0];                                     /* right vector's height: roll */
                float roll = asinf(-ry < -1 ? -1 : -ry > 1 ? 1 : -ry) * 57.29578f;
                if (g_recentre) {
                    /* v26: a recentre moves the head yaw's zero AND the head share S by the same step, so the view
                       (game heading - S + head yaw) doesn't jump and S keeps matching the head yaw: aim and view stay together */
                    AcquireSRWLockExclusive(&g_aim_lock);
                    float d = g_head_ok ? yaw - g_head_yaw0 : 0.f; while (d > 180.f) d -= 360.f; while (d < -180.f) d += 360.f;
                    if (!g_head_ok) d = 0.f;
                    g_head_yaw0 = yaw; g_aim_S -= d; g_aim_Sprev -= d; g_head_yaw = 0.f;
                    ReleaseSRWLockExclusive(&g_aim_lock);
                    g_recentre = 0; g_lean_recentre = 1; logf_("head tracking: recentred (facing %.0f deg, head share of the heading now %.1f deg)", yaw, (double)g_aim_S); }
                float y = yaw - g_head_yaw0; if (y > 180.f) y -= 360.f; if (y < -180.f) y += 360.f;
                g_head_yaw = y; g_head_pitch = pitch; g_head_roll = roll; g_head_ok = 1;
                for (int i = 0; i < 12; i++) g_head_abs[i] = (&m[0][0])[i];
                g_head_abs_ok = 1;
            } else g_head_ok = 0;
            sense_tick(g_vrsys, p);   /* v68 */
            Sleep(2);
        }
        /* end this session: the camera goes back to the game's own, the VR thread steps out, then OpenVR shuts down */
        g_vr_live = 0; g_head_ok = 0; MemoryBarrier();
        g_hand_idx[0] = g_hand_idx[1] = -1; sense_idle();   /* v68 */
        for (int w = 0; w < 300 && !g_vr_idle; w++) Sleep(10);
        logf_("head tracking: %s; closing this SteamVR session%s", g_vr_restart ? (g_ai_legacy == 1 ? "the Sense buttons go back to the v68 way" : "SteamVR stopped answering") : "VR stopped (numpad +)", g_vr_idle ? "" : " (VR thread still busy after 3 s)");
        if (shutdown) shutdown();
        g_vr_restart = 0;
        if (g_vr_want) { logf_("head tracking: reconnecting when SteamVR is back"); Sleep(3000); }
    }
    return 0;
}
static void current_offset(float *yaw, float *pitch) {
    *yaw = g_yaw; *pitch = g_pitch; g_roll_now = 0.f;
    if (g_head_on && g_head_ok) { *yaw += g_head_yaw; *pitch += g_head_pitch; g_roll_now = g_head_roll; }
    if (g_sweep) { double t = (double)GetTickCount64() / 1000.0; *yaw += (float)(35.0 * sin(t * 6.2831853 / 4.0)); *pitch += (float)(12.0 * sin(t * 6.2831853 / 3.0)); }
}
static volatile float g_roll;   /* degrees, from the headset only */
/* v19 level VR view: the view = the game camera's heading only (level, its pitch and roll dropped) turned by the
   whole head rotation since the recentre, as one rotation. v11-v18 added head yaw about the world's up and head pitch on
   top of the game's own pitch: with the game camera tilted that is not the head's rotation, so SteamVR's correction
   (which assumes the head's rotation) put each frame slightly wrong: the jaggedness on head turns. */
static volatile LONG g_level = 1;
static int vr_view_rows(float *t, float *mout, float *poff) {
    if (!(g_head_on && g_head_ok && g_head_abs_ok)) return 0;
    float m[12]; for (int i = 0; i < 12; i++) m[i] = g_head_abs[i];
    float y0 = g_head_yaw0;
    for (int i = 0; i < 12; i++) mout[i] = m[i];
    float r[3] = { t[0], t[1], 0.f }, n = sqrtf(r[0]*r[0] + r[1]*r[1]);
    if (n < 1e-3f) { float fx = t[4], fy = t[5], fn = sqrtf(fx*fx + fy*fy); if (fn < 1e-3f) return 0; r[0] = fy / fn; r[1] = -fx / fn; }
    else { r[0] /= n; r[1] /= n; }
    /* v25: the game's heading holds the head yaw put into its look input; take it out again (the view turns by the whole
       head rotation below), at the lag measured in the setter */
    float ky = (g_yaw - (float)(g_aim_lag ? g_aim_Sprev : g_aim_S)) * 0.01745329f;   /* numpad 4/6 extra heading, left positive */
    if (ky != 0.f) { float c = cosf(ky), s2 = sinf(ky), x = r[0] * c - r[1] * s2, y = r[0] * s2 + r[1] * c; r[0] = x; r[1] = y; }
    float f[3] = { -r[1], r[0], 0.f };                 /* forward = up x right, level */
    float u[3] = { 0.f, 0.f, 1.f };
    if (!head_aim_now()) {   /* v28: the game's own camera (third person, or head aiming off): keep its pitch, the head turns on top */
        float rr[3] = { t[0], t[1], t[2] }, ff[3] = { t[4], t[5], t[6] };
        float rn = sqrtf(rr[0]*rr[0] + rr[1]*rr[1] + rr[2]*rr[2]);
        if (rn > 1e-3f) { for (int i = 0; i < 3; i++) rr[i] /= rn;
            float dd = ff[0]*rr[0] + ff[1]*rr[1] + ff[2]*rr[2]; for (int i = 0; i < 3; i++) ff[i] -= dd * rr[i];
            float fn2 = sqrtf(ff[0]*ff[0] + ff[1]*ff[1] + ff[2]*ff[2]);
            if (fn2 > 1e-3f && fabsf(ff[2] / fn2) < 0.995f) { for (int i = 0; i < 3; i++) ff[i] /= fn2;
                if (ky != 0.f) { float c = cosf(ky), s2 = sinf(ky);
                    float x = rr[0] * c - rr[1] * s2, y = rr[0] * s2 + rr[1] * c; rr[0] = x; rr[1] = y;
                    x = ff[0] * c - ff[1] * s2; y = ff[0] * s2 + ff[1] * c; ff[0] = x; ff[1] = y; }
                for (int i = 0; i < 3; i++) { r[i] = rr[i]; f[i] = ff[i]; }
                u[0] = r[1]*f[2] - r[2]*f[1]; u[1] = r[2]*f[0] - r[0]*f[2]; u[2] = r[0]*f[1] - r[1]*f[0]; } } }
    float a = -y0 * 0.01745329f, ca = cosf(a), sa = sinf(a);
    float col[3][3];                                   /* head axes (right, up, back) in recentred tracking space */
    if (poff) {   /* v45: the head's position since the recentre, in the game's space (same axes as the rotation below) */
        float hp[3] = { m[3], m[7], m[11] };
        if (g_lean_recentre || !g_lean_ref_ok) { g_lean_recentre = 0; for (int q = 0; q < 3; q++) g_lean_ref[q] = hp[q]; g_lean_ref_ok = 1; }
        float d[3] = { hp[0] - g_lean_ref[0], hp[1] - g_lean_ref[1], hp[2] - g_lean_ref[2] }, dn = sqrtf(d[0]*d[0] + d[1]*d[1] + d[2]*d[2]);
        if (dn > g_lean_leash) { float k = (dn - g_lean_leash) / dn;   /* past the leash: the centre slides along with the head */
            for (int q = 0; q < 3; q++) { g_lean_ref[q] += d[q] * k; d[q] -= d[q] * k; } InterlockedIncrement64(&g_lean_slides); }
        float lx = d[0] * ca + d[2] * sa, ly = d[1], lz = -d[0] * sa + d[2] * ca;
        for (int q = 0; q < 3; q++) poff[q] = lx * r[q] + ly * u[q] - lz * f[q]; }
    for (int j = 0; j < 3; j++) { float vx = m[0*4+j], vy = m[1*4+j], vz = m[2*4+j];
        col[j][0] = vx * ca + vz * sa; col[j][1] = vy; col[j][2] = -vx * sa + vz * ca; }
    /* tracking (x right, y up, -z forward) -> game (r, z up, f) */
    #define MAPV(v, o) do { for (int q_ = 0; q_ < 3; q_++) (o)[q_] = (v)[0]*r[q_] + (v)[1]*u[q_] - (v)[2]*f[q_]; } while (0)
    float fw[3] = { -col[2][0], -col[2][1], -col[2][2] }, o[3];
    MAPV(col[0], o); t[0] = o[0]; t[1] = o[1]; t[2] = o[2];
    MAPV(fw, o);     t[4] = o[0]; t[5] = o[1]; t[6] = o[2];
    MAPV(col[1], o); t[8] = o[0]; t[9] = o[1]; t[10] = o[2];
    #undef MAPV
    return 1;
}
static void turn_rows(float *t, float yaw, float pitch) {   /* rows right, forward, up (stride 4 floats), Z up */
    const float up[3] = { 0, 0, 1 };
    float cy = cosf(yaw * 0.01745329f), sy = sinf(yaw * 0.01745329f);
    for (int r = 0; r < 3; r++) rot_axis(t + r * 4, up, cy, sy);
    float right[3] = { t[0], t[1], t[2] };
    float n = sqrtf(right[0]*right[0] + right[1]*right[1] + right[2]*right[2]);
    if (n > 1e-4f) { right[0] /= n; right[1] /= n; right[2] /= n;
        float cp = cosf(pitch * 0.01745329f), sp = sinf(pitch * 0.01745329f);
        rot_axis(t + 4, right, cp, sp); rot_axis(t + 8, right, cp, sp); }
    float roll = g_roll_now;
    if (roll != 0.f) {
        float fw[3] = { t[4], t[5], t[6] };
        float m = sqrtf(fw[0]*fw[0] + fw[1]*fw[1] + fw[2]*fw[2]);
        if (m > 1e-4f) { fw[0] /= m; fw[1] /= m; fw[2] /= m;
            float cr = cosf(roll * 0.01745329f), sr = sinf(roll * 0.01745329f);
            rot_axis(t + 0, fw, cr, sr); rot_axis(t + 8, fw, cr, sr); }
    }
}
/* v37 AER (alternate eye rendering): each published frame (one per game frame; run 36: sets == pictures) has its camera
   moved to one eye's position, left and right in turn. The eye rides with the frame's pose in the ring to the presented
   picture, and the headset shows that picture to that eye only. Not while zoomed, in screen mode or with VR stopped.
   Also measured: whether the game's own camera position follows our shift (it should not: the setter copies the
   camera system's frame over the published one every time) */
static int aer_shift(float *fr) {
    static float lraw[3], loff[3]; static int lhave;
    int on = g_st_mode == 3 && g_aer_ready && g_vr_live && g_out_on && g_zoom_mag < 1.01f && !g_screen;
    if (!on) { lhave = 0; return -1; }
    float raw[3] = { fr[12], fr[13], fr[14] };
    if (lhave) {
        float d[3] = { raw[0] - lraw[0], raw[1] - lraw[1], raw[2] - lraw[2] }, n2 = loff[0]*loff[0] + loff[1]*loff[1] + loff[2]*loff[2];
        if (n2 > 1e-6f && d[0]*d[0] + d[1]*d[1] + d[2]*d[2] < 0.25f) { g_aer_fbs += (double)((d[0]*loff[0] + d[1]*loff[1] + d[2]*loff[2]) / n2); g_aer_fbn++; } }
    LONG ey = g_aer_next & 1; g_aer_next = !ey;
    int se = g_aer_swap ? 1 - (int)ey : (int)ey; float st = g_st_strs[g_st_str % 6];
    float ox = g_eye_off[se][0] * st, oy = g_eye_off[se][1] * st, oz = g_eye_off[se][2] * st;   /* head space: x right, y up, z back */
    for (int q = 0; q < 3; q++) { loff[q] = ox * fr[q] + oy * fr[8 + q] - oz * fr[4 + q]; fr[12 + q] += loff[q]; lraw[q] = raw[q]; }
    lhave = 1; InterlockedIncrement64(&g_aer_set[ey]);
    return (int)ey;
}
/* v10: the camera system's published frame (game +0xa02cf40: rows right, forward, up, position), read in ~40 places
   (the render camera setup at +0xa81940 copies it). Written through the matrix setter +0x53af8b0 (rcx dst, rdx src). */

#define RVA_SETMTX   0x53af8b0u
typedef uint64_t (*setmtx_t)(void *dst, const void *src, void *a3, void *a4);
static setmtx_t g_setmtx_tramp;
static volatile LONG64 g_pub_sets, g_pub_turned;
/* v59: the game marks a frame as a camera cut in the published frame's flags (+0xa4, bits 2 and 3 = position / orientation cut).
   Game fn +0x4dacd70 (85 callers) answers "was there a cut?" from those bits; the ray-traced lighting (+0x229e60) and the
   renderer's history-valid byte (+0x765a642, fn +0x162ddb0) start over from nothing on it = the black, then dark and blurred
   pictures at the phone and at view changes. Cleared here, right after the copy, when the camera moved only a little. */
static volatile LONG g_hudmenu; static volatile LONG64 g_hudmenu_n, g_hudmenu_pics; static volatile float g_hudmenu_a;   /* v63: the HUD layer is a full-screen menu now (its average alpha, read from the small map); times it became one; pictures shown that way */
static float half_f(unsigned short h) { unsigned e = (h >> 10) & 31, m = h & 1023; float v = e == 0 ? (float)m / 16777216.f : e == 31 ? 65504.f : (float)(m + 1024) * (float)(1u << e) / 33554432.f; return h & 0x8000 ? -v : v; }
static volatile LONG64 g_mid_n; static volatile float g_mid_cap;   /* v61: pictures whose HUD middle the 3D pass drew; the nearness limit used (1 / metres) */
static volatile LONG g_cut_mode = 1, g_cuts_marked, g_cuts_hidden;   /* 0 = as the game sets it, 1 = hidden for small moves, 2 = always hidden */
static float g_cut_limit = 30.f;
uint64_t hk_setmtx(void *dst, const void *src, void *a3, void *a4) {
    uint64_t r = g_setmtx_tramp(dst, src, a3, a4);
    if (dst == (void *)(g_base + RVA_PUBFRAME)) {
        InterlockedIncrement64(&g_pub_sets);
        float *fr = (float *)dst;
        {   static float lp[3]; static int have; static LONG nl;
            uint16_t *pfl = (uint16_t *)((uint8_t *)dst + 0xa4), fl = *pfl;
            float dx = fr[12] - lp[0], dy = fr[13] - lp[1], dz = fr[14] - lp[2], dist = have ? sqrtf(dx * dx + dy * dy + dz * dz) : -1.f;
            if (fl & 0xC) {
                int hide = g_cut_mode == 2 || (g_cut_mode == 1 && have && dist == dist && dist < g_cut_limit);
                InterlockedIncrement(&g_cuts_marked);
                if (hide) { *pfl = (uint16_t)(fl & ~0xC); InterlockedIncrement(&g_cuts_hidden); }
                if (nl++ < 400) logf_("camera cut mark: the game marked this frame as a cut (flags 0x%04x, camera moved %.2f m since the frame before): %s",
                    fl, dist, hide ? "HIDDEN from the game's own code (lighting and picture history keep going, no black)" :
                    g_cut_mode == 0 ? "left as it is (vrprobe-cut.txt says off)" : !have ? "left as it is (first frame)" : "left as it is (a real jump: over the limit)");
            }
            lp[0] = fr[12]; lp[1] = fr[13]; lp[2] = fr[14]; have = 1;
        }
        if (g_pubsnap) { g_pubsnap = 0; uint16_t fl = *(uint16_t *)((uint8_t *)dst + 0xa4);
            logf_("camera frame: +40 %.3f %.3f %.3f %.3f | fov %.2f near %.3f far %.1f +5c %.3f | +60 %.3f %.3f %.3f %.3f +70 %.3f | +74 %.3f %.3f %.3f %.3f %.3f %.3f %.3f %.3f | +94 %.3f %.3f +9c %.3f | +a0 %.3f flags 0x%04x",
                  fr[16], fr[17], fr[18], fr[19], fr[20], fr[21], fr[22], fr[23], fr[24], fr[25], fr[26], fr[27], fr[28],
                  fr[29], fr[30], fr[31], fr[32], fr[33], fr[34], fr[35], fr[36], fr[37], fr[38], fr[39], fr[40], fl); }
        {   /* v44: every change of the camera's profile, with the measured orbit radius: which cameras are first person
               in a vehicle (run 43: the cab view carries +60 1.5 like third person), for the stick up/down lock there */
            static float s40 = -9.f, s41, s60 = -9.f, s70 = -9.f, snr = -9.f, sfv = -9.f; static uint64_t lt; static int nl; uint64_t now = GetTickCount64(); int fvg = fr[20] > 5.f && fr[20] < 80.f;   /* v46: the game's own FOV too (ours is 85+) */
            if ((fabsf(fr[16] - s40) > 0.01f || fabsf(fr[17] - s41) > 0.01f || fabsf(fr[24] - s60) > 0.01f || fabsf(fr[28] - s70) > 4.f || fabsf(fr[21] - snr) > 0.005f || (fvg && fabsf(fr[20] - sfv) > 3.f)) && now - lt > 300 && nl < 900) {
                int c = g_cls; if (c < 0 || c > 2) c = 2; lt = now; nl++;
                logf_("camera profile changed: +40 %.3f %.3f %.3f %.3f | fov %.2f near %.3f | +60 %.3f %.3f %.3f %.3f +70 %.3f | +74 %.3f %.3f %.3f | camera type %s, its orbit radius so far %.2f m, treated as %s person",
                      fr[16], fr[17], fr[18], fr[19], fr[20], fr[21], fr[24], fr[25], fr[26], fr[27], fr[28], fr[29], fr[30], fr[31], c == 0 ? "A" : c == 1 ? "B" : "unknown", (double)g_cls_R[c], g_fp ? "FIRST" : "THIRD");
                s40 = fr[16]; s41 = fr[17]; s60 = fr[24]; s70 = fr[28]; snr = fr[21]; if (fvg) sfv = fr[20]; } }
        {   /* v64 (the tester, run 65: in the map's tilted 3D view the icons sat beside their places): with no game pictures the game still
               publishes a camera 60 times a second (the map's own), and the head turn and FOV lock went into it while the icons
               are placed with the game's own camera. 12 published frames in a row without an upscaler call = map or pause:
               the camera is left as the game made it (a hitch publishes nothing, so it does not count) */
            static LONG64 lc = -1; static int since, nl; LONG64 c = g_ffx_calls;
            if (c != lc) { lc = c; since = 0; } else if (since < 1000) since++;
            LONG ng = since >= 12;
            if (ng != g_nogame) { g_nogame = ng; if (nl++ < 300) logf_("camera: %s", ng ? "no game pictures (map or pause): the game's own camera and FOV, no head turn, until game pictures come back" : "game pictures again: head turn and FOV lock back"); } }
        int fpraw = fr[24] > 0.01f && fr[24] < 1.2f;   /* v45: the first-person block (v32 rule), before anything is written */
        {   /* v45: the cab view and "weapon out", from the game's own values of this frame; every change logged with the block */
            static int cn, wn, nl;
            /* v46: the whole of run 44: +74 and +78 are focus values (a second vehicle's cab: +74 1.9-2.0; +78 up to 0.85 for seconds
               with a weapon out in the cab; third person aiming on foot: +78 0.58), so they cannot tell the cab. What both cabs
               share and no on-foot third-person camera has: +70 = 42 (55 with a weapon out; third person 7-27, view-switch blip 30)
               and the game's own FOV 42.95 (third person 49.55) */
            int cabraw = g_cls == 1 && fr[24] >= 1.2f && fr[28] >= 36.f && fr[20] > 30.f && fr[20] < 48.5f && fr[21] > 0.f && fr[21] < 0.1f && fr[16] > 0.42f && fr[16] < 0.58f;
            if (cabraw != (int)g_cab) { if (++cn >= 4) { cn = 0; g_cab = cabraw;
                if (nl++ < 400) logf_("vehicle cab view: %s (+40 %.3f | fov %.2f near %.3f | +60 %.3f +70 %.3f | +74 %.3f +78 %.3f | camera type %s, orbit radius %.2f m)%s", cabraw ? "ON: stick up/down locked, view held level" : "off",
                    fr[16], fr[20], fr[21], fr[24], fr[28], fr[29], fr[30], g_cls == 0 ? "A" : g_cls == 1 ? "B" : "unknown", (double)g_cls_R[g_cls == 0 ? 0 : g_cls == 1 ? 1 : 2], g_headaim ? "" : " (head aiming is off: no lock)"); } } else cn = 0;
            {   /* v51 (the tester, run 49): a weapon out in the cab: the cab block with +70 55 (42 unarmed; run 49: 42 -> 46 -> 55 in 0.3 s) */
                static int kn; int cw = g_cab && cabraw && fr[28] > (g_cabw ? 47.f : 52.f);
                if (cw != (int)g_cabw) { if (++kn >= 3) { kn = 0; g_cabw = cw;
                    if (nl++ < 400) logf_("weapon out in the vehicle: %s (+70 %.3f, +60 %.3f %.3f, fov %.2f, +74 %.3f +78 %.3f)", cw ? "YES: head aiming on (the head turns the game's camera), the stick lock off" : "no: the stick lock back",
                        fr[28], fr[24], fr[25], fr[20], fr[29], fr[30]); } } else kn = 0; }
            int wraw = fpraw && fr[28] > 45.f;
            if (wraw != (int)g_weap) { if (++wn >= 3) { wn = 0; g_weap = wraw;
                if (nl++ < 400) logf_("weapon out in first person: %s (+70 %.3f, +60 %.3f %.3f, +40 %.3f %.3f, fov %.2f)", wraw ? "YES" : "no", fr[28], fr[24], fr[25], fr[16], fr[17], fr[20]); } } else wn = 0;
            /* v47: the phone (runs 44 and 45: +70 settles at 50.0 with the game's FOV at 51.0; a weapon out is 55 at 54.02, aiming 65) */
            static int pn; int praw = fpraw && fr[24] > 0.15f && fr[24] < 0.25f && fr[25] > 0.9f && fr[28] > 47.f && fr[28] < 52.5f && fr[20] > 49.f && fr[20] < 53.f;
            if (praw != (int)g_phone) { if (++pn >= 6) { pn = 0; g_phone = praw;
                if (nl++ < 400) logf_("phone up in first person: %s (+70 %.3f, +60 %.3f %.3f, fov %.2f, +74 %.3f +78 %.3f)", praw ? "YES" : "no", fr[28], fr[24], fr[25], fr[20], fr[29], fr[30]); } } else pn = 0; }
        { float fz = fr[6]; if (fz > 1.f) fz = 1.f; if (fz < -1.f) fz = -1.f; g_game_pitch = asinf(fz) * 57.29578f; g_game_pitch_ok = 1; }
        {   /* v28 guessed first/third person from the near plane: run 28 showed 0.05 in both (0.15 only in cutscenes) */
            float nr = fr[21]; if (nr > 0.f && nr < 10.f) g_cam_near = nr;
            float p60 = fr[24]; g_prof60 = p60; if (p60 > 0.01f && p60 < 10.f) g_fp_prof = p60 < 1.2f; }
        if (g_fovlock && g_lockfov > 30.f && g_vr_live && !g_screen && !g_nogame) {   /* VR stopped or screen mode: the game's own FOV */   /* v64: map / pause too */
            /* v26: zoom (binoculars, the phone's camera, scopes): when the game narrows its view well below its normal
               one, the headset view narrows by the same magnification instead of staying at the full lock */
            /* v27: run 26: the menu fed our own written FOV back in (base 112, zoom stuck on), aiming down sights
               (x1.5) counted as zoom, and the narrowed picture showed at its true size (a small box). Now: values we
               wrote are ignored, zoom starts at x1.8 (ends below x1.6), and the headset stretches the zoomed picture
               over the whole view (see the copy and the VR thread) */
            static float base, wfull, wzoom; static uint64_t lt; static int zoomed; uint64_t now = GetTickCount64();
            float gf = fr[20], dt = lt ? (float)(now - lt) / 1000.f : 0.f; lt = now; if (dt > 0.5f) dt = 0.5f;
            if (g_zoom_reset) { g_zoom_reset = 0; base = 0.f; }
            int echo = (wfull > 0.f && fabsf(gf - wfull) < 0.05f) || (wzoom > 0.f && fabsf(gf - wzoom) < 0.05f);
            /* v54 (the tester, run 52: with long guns the game narrows its view to 23-34 deg down the iron sights, which the x1.8 rule took
               for a zoom: the whole headset view zoomed in and went flat. He wants the view to stay as in hip fire; only a real
               scope may zoom). The aiming camera on foot (first-person block, +64 below 0.95) never counts as zoom now and does
               not pull the normal-view estimate down; scopes and binoculars carry their own block and zoom as before */
            int bino0 = fabsf(fr[24] - 1.f) < 0.01f && fabsf(fr[26] - 650.f) < 1.f, aimblk = fpraw && fr[25] < 0.95f && !bino0;
            if (gf > 1.f && gf < 100.f && !echo) {
                g_gfov_raw = gf;
                if (base <= 0.f || gf >= base) base = gf;
                else if (!zoomed && !aimblk) { base -= 3.f * dt; if (base < gf) base = gf; }   /* slow camera changes followed */
                if (base > 90.f) base = 90.f;
                float m = tanf(base * 0.5f * 0.01745329f) / tanf(gf * 0.5f * 0.01745329f);
                /* v36: binoculars carry their own camera block (+60 = 1.0, +68 = 650, seen on foot and in cars). In a car
                   they magnify only x1.5-1.9, so run 35 flipped zoom on/off around the x1.8/x1.6 rule (choppy). With
                   that block, any magnification counts as zoom */
                int bino = fabsf(fr[24] - 1.f) < 0.01f && fabsf(fr[26] - 650.f) < 1.f;
                int z = g_zoom_on && !aimblk && (bino ? m > 1.05f : zoomed ? m > 1.6f : m > 1.8f);
                float lock = g_lockfov;
                if (z) lock = 2.f * atanf(tanf(lock * 0.5f * 0.01745329f) / m) * 57.29578f;
                if (z != zoomed) { zoomed = z; logf_("zoom: %s%s (game view %.1f deg, normal %.1f, x%.2f) | camera +60 %.3f %.3f %.3f %.3f +70 %.3f +40 %.3f %.3f", z ? "ON, headset view magnified" : "off", bino ? " (binoculars)" : "", gf, base, m,
                                                    fr[24], fr[25], fr[26], fr[27], fr[28], fr[16], fr[17]); }
                if (z) { wzoom = lock; g_zoom_mag = m; } else { wfull = lock; g_zoom_mag = 1.f; }
                fr[20] = lock;
            } else if (echo) fr[20] = zoomed ? wzoom : wfull;
            else { fr[20] = g_lockfov; wfull = g_lockfov; }
        } else if (fr[20] > 1.f && fr[20] < 100.f) g_gfov_raw = fr[20];
        if (g_doftest == 1) { fr[16] = 0.f; fr[17] = 0.f; fr[18] = 100000.f; fr[19] = 100000.f; }
        else if (g_doftest == 2) fr[28] = 0.f;
        else if (g_doftest == 3) { fr[31] = 5000.f; fr[32] = 10000.f; }
        {   /* v25: which frame's look delta the published heading holds: compare its change with what went in */
            static float lh; static double s1, s2; static int have; static double e0, e1; static LONG64 n;
            double S = g_aim_S; float hd = atan2f(fr[1], fr[0]) * 57.29578f;
            if (have) { float dh = hd - lh; if (dh > 180.f) dh -= 360.f; if (dh < -180.f) dh += 360.f;
                double i0 = S - s1, i1 = s1 - s2;
                if (g_cabw && fabsf(dh) < 20.f) { double ii = g_aim_lag ? i1 : i0; g_cw_in += fabs(ii); g_cw_ms += fabs(dh - ii); }   /* v51 */
                if (fabs(i0) + fabs(i1) > 0.3 && fabsf(dh) < 20.f) { e0 += fabs(dh - i0); e1 += fabs(dh - i1); n++;
                    if (n >= 60) { LONG lag = e1 < e0 * 0.6 ? 1 : 0; if (lag != g_aim_lag) logf_("head aiming: the game's heading takes the head's turn %s", lag ? "one frame later" : "in the same frame"); g_aim_lag = lag;
                        static int k; if (k++ % 10 == 0) logf_("head aiming: heading vs head turn mismatch %.2f deg (same frame) / %.2f (one frame later), per frame", e0 / n, e1 / n);
                        e0 = e1 = 0; n = 0; } } }
            lh = hd; s2 = s1; s1 = S; have = 1; g_aim_Sprev = s2; }
        {   /* v30: learn how far the game camera's pitch moves per degree of pitch look input (same frame and one later) */
            static float lgp, lu; static int have; static double sxy0, sxy1, sxx; static int ns;
            float gp = g_game_pitch; int fresh = g_pu_tag == g_pub_sets - 1; float u = fresh ? g_pu : 0.f;
            if (have && fresh && head_aim_now() && !g_cabw && fabsf(gp) < 60.f && fabsf(lgp) < 60.f && fabsf(u) > 0.1f && fabsf(u) < 20.f) {
                float dg = gp - lgp; sxy0 += dg * u; sxy1 += dg * lu; sxx += u * u; ns++;
                if (ns >= 40) { float k0 = (float)(sxy0 / sxx), k1 = (float)(sxy1 / sxx), k = g_pk;
                    if (fabsf(k0) >= 0.5f && fabsf(k0) <= 2.f) k = 0.5f * k + 0.5f * k0;
                    else if (k0 < -0.5f) k = -fabsf(k);   /* the game's pitch goes the other way */
                    if (k > -0.5f && k < 0.5f) k = k < 0.f ? -0.5f : 0.5f;
                    static int c; if (c++ % 5 == 0 || fabsf(k - g_pk) > 0.1f) logf_("head aiming pitch: game camera moves %.2f deg per deg of look input (same frame), %.2f (one frame later); using %.2f", k0, k1, k);
                    g_pk = k; sxy0 = sxy1 = sxx = 0; ns = 0; } }
            lgp = gp; lu = u; have = 1; }
        {   /* v51: and for head aiming with a weapon out in the cab */
            static float lgp; static int have, wasw; static double sxy, sxx; static int ns;
            float gp = g_game_pitch; int fresh = g_pu_tag == g_pub_sets - 1; float u = fresh ? g_pu : 0.f; int cw = g_cabw && head_aim_now();
            if (have && wasw && cw && fresh && fabsf(gp) < 60.f && fabsf(lgp) < 60.f && fabsf(u) > 0.1f && fabsf(u) < 20.f) {
                sxy += (gp - lgp) * u; sxx += u * u; ns++;
                if (ns >= 40) { float k0 = (float)(sxy / sxx), k = g_pkw;
                    if (fabsf(k0) >= 0.5f && fabsf(k0) <= 2.f) k = 0.5f * k + 0.5f * k0;
                    else if (k0 < -0.5f) k = -fabsf(k);
                    if (k > -0.5f && k < 0.5f) k = k < 0.f ? -0.5f : 0.5f;
                    static int c; if (c++ % 5 == 0 || fabsf(k - g_pkw) > 0.1f) logf_("weapon in the vehicle, pitch: game camera moves %.2f deg per deg of look input; using %.2f", k0, k);
                    g_pkw = k; sxy = sxx = 0; ns = 0; } }
            lgp = gp; have = 1; wasw = cw; }
        {   /* v45: the same for the cab view (its own response; the car's own pitching averages out) */
            static float lgp; static int have, wasl; static double sxy, sxx; static int ns;
            float gp = g_game_pitch; int fresh = g_pu_tag == g_pub_sets - 1; float u = fresh ? g_pu : 0.f; int lk = g_cab_lock;
            if (have && wasl && lk && fresh && fabsf(gp) < 60.f && fabsf(lgp) < 60.f && fabsf(u) > 0.1f && fabsf(u) < 20.f) {
                sxy += (gp - lgp) * u; sxx += u * u; ns++;
                if (ns >= 40) { float k0 = (float)(sxy / sxx), k = g_pkc;
                    if (fabsf(k0) >= 0.5f && fabsf(k0) <= 2.f) k = 0.5f * k + 0.5f * k0;
                    else if (k0 < -0.5f) k = -fabsf(k);
                    if (k > -0.5f && k < 0.5f) k = k < 0.f ? -0.5f : 0.5f;
                    static int c; if (c++ % 5 == 0 || fabsf(k - g_pkc) > 0.1f) logf_("cab lock pitch: game camera moves %.2f deg per deg of look input; using %.2f", k0, k);
                    g_pkc = k; sxy = sxx = 0; ns = 0; } }
            lgp = gp; have = 1; wasl = lk; }
        {   /* v31: orbit radius of the camera running now: sideways move of the camera per radian of its turn. A third-person
               camera swings round the player (2-5 m), a first-person one turns about the head (under 0.5 m) */
            static float lp[3], lyaw; static int lc = -1; static double sxy[3], sxx[3]; static int ns[3];
            int c = g_cls; if (c < 0 || c > 2) c = 2;
            float yaw = atan2f(fr[5], fr[4]);
            if (lc == c) {
                float dyaw = yaw - lyaw; while (dyaw > 3.14159265f) dyaw -= 6.2831853f; while (dyaw < -3.14159265f) dyaw += 6.2831853f;
                float d[3] = { fr[12] - lp[0], fr[13] - lp[1], fr[14] - lp[2] };
                float rx = fr[0], ry = fr[1], rn = sqrtf(rx * rx + ry * ry);
                if (rn > 1e-3f && fabsf(dyaw) > 0.005f && fabsf(dyaw) < 0.35f && d[0]*d[0] + d[1]*d[1] + d[2]*d[2] < 1.f) {
                    float lat = (d[0] * rx + d[1] * ry) / rn;
                    sxy[c] = sxy[c] * 0.98 + lat * dyaw; sxx[c] = sxx[c] * 0.98 + dyaw * dyaw; ns[c]++;
                    if (ns[c] >= 20 && sxx[c] > 0.01) {
                        float R = fabsf((float)(sxy[c] / sxx[c])); g_cls_R[c] = R;
                        LONG v = g_cls_tp[c], nv = R > 1.0f ? 1 : R < 0.6f ? 0 : v;
                        if (nv != v) { g_cls_tp[c] = nv;
                            logf_("camera type %s measured: orbit radius %.2f m = %s person (camera profile says %s, +60 %.2f)", c == 0 ? "A" : c == 1 ? "B" : "unknown", R, nv ? "THIRD" : "FIRST",
                                  g_fp_prof < 0 ? "nothing" : g_fp_prof ? "FIRST" : "THIRD", (double)g_prof60); }
                    } } }
            lp[0] = fr[12]; lp[1] = fr[13]; lp[2] = fr[14]; lyaw = yaw; lc = c; }
        float hm[12], lo[3] = { 0.f, 0.f, 0.f }; float gfw[3] = { fr[4], fr[5], fr[6] };
        if (g_screen || g_nogame) { /* v34 screen mode: the game's own camera, shown on a flat screen */   /* v64: map / pause too */ }
        else if (g_early && g_level && !g_sweep && vr_view_rows(fr, hm, lo)) {
            {   /* v45 leaning: the head's movement goes into the camera position; it glides in and out (0.3 s / 0.4 s),
                   and stays 0.6 s after its reason ends (weapon put away, out of the car) */
                static uint64_t lt, lwant; uint64_t now = GetTickCount64(); float dt = lt ? (float)(now - lt) / 1000.f : 0.f; lt = now; if (dt > 0.1f) dt = 0.1f;
                int aimc = fpraw && fr[25] < 0.95f; if (aimc != (int)g_aimcam) { g_aimcam = aimc; static int nl; if (nl++ < 300) logf_("aiming on foot: %s (+60 %.3f %.3f, +70 %.3f, fov %.2f)%s", aimc ? "YES" : "no", fr[24], fr[25], fr[28], fr[20], aimc && g_lean_w > 0.f ? ": hip aim leans freely, down the sights in and out only" : ""); }
                /* v54 (the tester, run 52): hip aim (the game's view stays near 40 deg) leans every way, sideways too; down the sights (the
                   game narrows its view: 32-34 deg handguns, 23-34 long guns) only in and out, as before */
                { float gv = g_gfov_raw; int sg = aimc && gv > 1.f && (g_sights ? gv < 38.8f : gv < 37.5f);
                  if (sg != (int)g_sights) { g_sights = sg; static int nl2; if (nl2++ < 300) logf_("down the sights: %s (the game's own view %.1f deg): %s", sg ? "YES" : "no", gv, sg ? "leaning in and out only" : aimc ? "hip aim, leaning every way" : "not aiming"); }
                  if (aimc) { if (sg) InterlockedIncrement64(&g_sights_n); else InterlockedIncrement64(&g_hipaim_n); } }
                LONG md = g_lean; int cab = g_cab, want = md == 3 ? (fpraw || cab) : md == 1 ? (cab || (fpraw && (g_weap || g_phone))) : md == 2 ? (cab || (fpraw && g_phone)) : 0;
                if (want) lwant = now; else if (md && lwant && now - lwant < 600) want = 1;
                float w = g_lean_w + (want ? dt / 0.3f : -dt / 0.4f); if (w > 1.f) w = 1.f; if (w < 0.f) w = 0.f; g_lean_w = w;
                /* v49 (the tester, after v48 switched leaning off while aiming): while aiming on foot the head may lean IN and OUT but not
                   sideways (nor up/down): only the part of its movement along the game's aim line (where the gun points) moves the
                   camera, so the sights stay lined up. Glides between the two over 0.2 s */
                static float sa; sa += (g_sights && !cab ? dt : -dt) / 0.2f; if (sa > 1.f) sa = 1.f; if (sa < 0.f) sa = 0.f;
                if (sa > 0.f) { float gn = sqrtf(gfw[0]*gfw[0] + gfw[1]*gfw[1] + gfw[2]*gfw[2]);
                    if (gn > 1e-3f) { float am = (lo[0]*gfw[0] + lo[1]*gfw[1] + lo[2]*gfw[2]) / (gn * gn), k = sa * sa * (3.f - 2.f * sa);
                        for (int q = 0; q < 3; q++) lo[q] += (am * gfw[q] - lo[q]) * k; } }
                if (w > 0.f) { float sw = w * w * (3.f - 2.f * w), a2 = 0.f;
                    for (int q = 0; q < 3; q++) { float o = lo[q] * sw; fr[12 + q] += o; a2 += o * o; }
                    a2 = sqrtf(a2); g_lean_s += a2; if (a2 > g_lean_max) g_lean_max = a2; InterlockedIncrement64(&g_lean_n); } }
            InterlockedIncrement64(&g_pub_turned); int aeye = aer_shift(fr); ring_put_m(fr, hm, aeye);
            if (head_aim_now()) {   /* v30: where the game aims (its own camera, the gun follows it) vs the picture's centre */
                float yg = atan2f(gfw[1], gfw[0]) * 57.29578f, yv = atan2f(fr[5], fr[4]) * 57.29578f, dy = yv - yg;
                while (dy > 180.f) dy -= 360.f; while (dy < -180.f) dy += 360.f;
                float pg = asinf(fmaxf(-1.f, fminf(1.f, gfw[2]))) * 57.29578f, pv = asinf(fmaxf(-1.f, fminf(1.f, fr[6]))) * 57.29578f, dp = pv - pg;
                g_ad_y += fabsf(dy); g_ad_p += fabsf(dp); g_ad_ys += dy; g_ad_ps += dp; g_ad_gp += pg; g_ad_hp += pv;
                float a = sqrtf(dy * dy + dp * dp); if (a > g_ad_max) g_ad_max = a; g_ad_n++;
                if (g_cabw) { g_cw_y += fabsf(dy); g_cw_p += fabsf(dp); if (a > g_cw_max) g_cw_max = a; g_cw_n++; } }
        } else if (g_early) {
            float yaw, pitch; current_offset(&yaw, &pitch);
            if (yaw != 0.f || pitch != 0.f || g_roll_now != 0.f) { turn_rows((float *)dst, yaw, pitch); InterlockedIncrement64(&g_pub_turned); }
            ring_put((const float *)dst);
            g_last_applied_yaw = yaw; g_last_applied_pitch = pitch;
        }
    }
    return r;
}
void hk_setcam(void *vp, const float *m, uint8_t flag) {
    uint8_t *mo = *(uint8_t *volatile *)(g_base + RVA_MAINVPO);
    if (!mo || vp != (void *)(mo + 0x10)) { InterlockedIncrement64(&g_cam_other); g_setcam_tramp(vp, m, flag); return; }
    InterlockedIncrement64(&g_cam_main);
    record_cam_caller((uintptr_t)__builtin_return_address(0), (uintptr_t)__builtin_frame_address(0), flag);
    float yaw, pitch; current_offset(&yaw, &pitch);
    if (0) { double t = (double)GetTickCount64() / 1000.0; yaw += (float)(35.0 * sin(t * 6.2831853 / 4.0)); pitch += (float)(12.0 * sin(t * 6.2831853 / 3.0)); }
    if (g_early || (yaw == 0.f && pitch == 0.f && g_roll_now == 0.f)) { if (!g_early) g_last_applied_yaw = g_last_applied_pitch = 0.f; g_setcam_tramp(vp, m, flag); return; }
    __attribute__((aligned(16))) float t[16];
    memcpy(t, m, 64);
    turn_rows(t, yaw, pitch);
    g_last_applied_yaw = yaw; g_last_applied_pitch = pitch;
    InterlockedIncrement64(&g_cam_changed);
    g_setcam_tramp(vp, t, flag);
}
static void *alloc_near(uint8_t *target) {
    SYSTEM_INFO si; GetSystemInfo(&si);
    uintptr_t g = si.dwAllocationGranularity;
    for (uintptr_t d = g; d < 0x70000000u; d += g) {
        uintptr_t a = ((uintptr_t)target - d) & ~(g - 1);
        void *p = VirtualAlloc((void *)a, 4096, MEM_RESERVE | MEM_COMMIT, PAGE_EXECUTE_READWRITE);
        if (p) return p;
        a = ((uintptr_t)target + EXE_SIZE + d) & ~(g - 1);
        p = VirtualAlloc((void *)a, 4096, MEM_RESERVE | MEM_COMMIT, PAGE_EXECUTE_READWRITE);
        if (p) return p;
    }
    return 0;
}
/* suspend every other thread; 1 if none is stopped inside [lo, hi) */
static int suspend_all(HANDLE *hs, int cap, int *nh, uintptr_t lo, uintptr_t hi) {
    HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0);
    if (snap == INVALID_HANDLE_VALUE) return 0;
    THREADENTRY32 te; te.dwSize = sizeof te; DWORD me = GetCurrentThreadId(), pid = GetCurrentProcessId(); int ok = 1; *nh = 0;
    for (BOOL b = Thread32First(snap, &te); b; b = Thread32Next(snap, &te)) {
        if (te.th32OwnerProcessID != pid || te.th32ThreadID == me || *nh >= cap) continue;
        HANDLE t = OpenThread(THREAD_GET_CONTEXT | THREAD_SUSPEND_RESUME, FALSE, te.th32ThreadID);
        if (!t) continue;
        if (SuspendThread(t) == (DWORD)-1) { CloseHandle(t); continue; }
        hs[(*nh)++] = t;
        CONTEXT c; memset(&c, 0, sizeof c); c.ContextFlags = CONTEXT_CONTROL;
        if (GetThreadContext(t, &c) && c.Rip > lo && c.Rip < hi) ok = 0;
    }
    CloseHandle(snap);
    return ok;
}
static void resume_all(HANDLE *hs, int nh) { for (int i = 0; i < nh; i++) { ResumeThread(hs[i]); CloseHandle(hs[i]); } }
/* ---- v12 (test 4): the game's finished frame into the headset ----
   Present is caught by patching IDXGISwapChain's shared vtable in dxgi.dll (found through a throwaway swapchain).
   At each Present the back buffer is copied into the middle of a black "eye" texture sized for the headset's
   field of view at the game's own field of view, and that texture is submitted to SteamVR for both eyes
   (mono, placed with the head pose the frame was drawn with). Numpad 3 turns headset output off/on. */
static __thread ID3D12CommandQueue *t_lastq; static volatile LONG g_ndirect;
typedef struct { float uMin, vMin, uMax, vMax; } vrtb_t;
typedef struct { void *handle; int32_t type; int32_t colorspace; float pose[3][4]; } vrtexpose_t;   /* Texture_t + pose */
typedef struct { ID3D12Resource *res; ID3D12CommandQueue *q; uint32_t node; } d3d12tex_t;
static volatile LONG g_out_on = 1;
typedef struct { float fwd[3]; float m[12]; float pos[3]; int eye; volatile LONG64 seq; } posering_t;   /* v37: position and AER eye */
static posering_t g_ring[16]; static volatile LONG64 g_ringseq;
static float g_present_pose[12]; static volatile LONG g_present_pose_ok;
static float g_pose_hist[8][12]; static volatile LONG g_pose_hn; static volatile LONG g_pose_delay = 1;   /* v20: 1 by default (the tester: steadiest) */

static volatile LONG64 g_pose_matched, g_pose_missed;
static void ring_put_m(const float *turned, const float *m, int eye) {   /* v19: with the exact head pose the view was built from */
    LONG64 s = InterlockedIncrement64(&g_ringseq);
    posering_t *r = &g_ring[s & 15];
    r->seq = 0; MemoryBarrier();
    r->fwd[0] = turned[4]; r->fwd[1] = turned[5]; r->fwd[2] = turned[6];
    r->pos[0] = turned[12]; r->pos[1] = turned[13]; r->pos[2] = turned[14]; r->eye = eye;
    for (int i = 0; i < 12; i++) r->m[i] = m[i];
    MemoryBarrier(); r->seq = s;
}
static void ring_put(const float *turned) {
    if (!g_head_abs_ok) return;
    LONG64 s = InterlockedIncrement64(&g_ringseq);
    posering_t *r = &g_ring[s & 15];
    r->seq = 0; MemoryBarrier();
    r->fwd[0] = turned[4]; r->fwd[1] = turned[5]; r->fwd[2] = turned[6];
    r->pos[0] = turned[12]; r->pos[1] = turned[13]; r->pos[2] = turned[14]; r->eye = -1;
    for (int i = 0; i < 12; i++) r->m[i] = g_head_abs[i];
    MemoryBarrier(); r->seq = s;
}
static volatile LONG64 g_pose_err_mdeg;   /* sum of the matched angle error, millidegrees */
static volatile LONG64 g_pose_row[6];      /* which viewport row (+0xc0/d0/e0, +/-) matched the turned forward */
static volatile LONG g_pose_diag;
/* v21: the game keeps two viewport sets (indices at 0xa210d10/14): one the render thread draws, one the main thread is
   already filling for the next frame. v15-v20 took whichever matched best, and both match exactly (each its own frame),
   so the headset got the next frame's head pose about half the time: the jitter. Now: each set's exact frame, then the
   OLDER one (the frame being drawn). numpad * cycles: older (default) / newer / v20's choice, to compare. */
static volatile LONG g_pick = 3;   /* 3 = the set whose projection carries this frame's jitter (exact), else the older */
static volatile LONG64 g_pick_gap[4], g_pick_one, g_jit_hit[2], g_jit_none, g_jit_older, g_jit_newer;
static LONG64 g_last_pick_seq; static volatile LONG64 g_cont_used, g_seq_jump, g_hitch_slow;   /* v22 */
static int proj_has_jitter(const float *pm, float jx, float jy) {   /* the drawn frame's projection holds 2*jitter/size */
    static const int cand[4] = { 8, 9, 2, 6 }; int hx = 0, hy = 0;
    for (int k = 0; k < 4; k++) { float v = fabsf(pm[cand[k]]);
        if (fabsf(jx) > 2e-5f && fabsf(v - fabsf(jx)) < fabsf(jx) * 1e-3f + 1e-7f) hx = 1;
        if (fabsf(jy) > 2e-5f && fabsf(v - fabsf(jy)) < fabsf(jy) * 1e-3f + 1e-7f) hy = 1; }
    return hx + hy;
}
static void ring_match_render(const uint8_t *dsc) {
    uint8_t *arr = g_base + 0xa94bbb0u;
    int bi[2] = { -1, -1 }; float bd[2] = { -2.f, -2.f }; LONG64 bs[2] = { 0, 0 };
    for (int e = 0; e < 2; e++) {
        int32_t idx = *(int32_t *)(g_base + 0xa210d10u + 4 * e);
        if (idx < 0 || idx > 3) continue;
        float *f = (float *)(arr + idx * 0x730 + 0xe0);      /* -(+0xe0) = forward (v16 found) */
        float n = sqrtf(f[0]*f[0] + f[1]*f[1] + f[2]*f[2]); if (n < 1e-3f) continue;
        for (int i = 0; i < 16; i++) {
            posering_t *r = &g_ring[i]; LONG64 s = r->seq; if (!s) continue;
            float d = -(f[0]*r->fwd[0] + f[1]*r->fwd[1] + f[2]*r->fwd[2]) / n;
            if (d > bd[e] || (d == bd[e] && s > bs[e])) { bd[e] = d; bi[e] = i; bs[e] = s; }
        }
    }
    int ok0 = bi[0] >= 0 && bd[0] > 0.9999f, ok1 = bi[1] >= 0 && bd[1] > 0.9999f, pick = -1;
    {   /* v22: game frame time, for the hitch log */
        static LONG64 lq, f; LARGE_INTEGER q; if (!f) { LARGE_INTEGER fq; QueryPerformanceFrequency(&fq); f = fq.QuadPart; } QueryPerformanceCounter(&q);
        if (lq) { double ms = (double)(q.QuadPart - lq) * 1000.0 / (double)f; if (ms > 60.0 && ms < 5000.0) { InterlockedIncrement64(&g_hitch_slow);
            static uint64_t lt; uint64_t now = GetTickCount64(); if (now - lt > 250) { lt = now; logf_("hitch log: game frame took %.0f ms", ms); } } }
        lq = q.QuadPart; }
    int jset = -1;
    {   const float *jt = (const float *)(dsc + D_JITTER); const uint32_t *rs = (const uint32_t *)(dsc + D_RENDER);
        if (rs[0] >= 256 && rs[1] >= 256) {
            float jx = 2.f * jt[0] / (float)rs[0], jy = 2.f * jt[1] / (float)rs[1]; int sc[2] = { 0, 0 };
            for (int e = 0; e < 2; e++) { int32_t idx = *(int32_t *)(g_base + 0xa210d10u + 4 * e);
                if (idx >= 0 && idx <= 3) sc[e] = proj_has_jitter((const float *)(arr + idx * 0x730 + 0x80), jx, jy); }
            if (sc[0] > sc[1]) jset = 0; else if (sc[1] > sc[0]) jset = 1;
            if (jset >= 0) { InterlockedIncrement64(&g_jit_hit[jset]);
                { static int nl; if (nl < 8 && (fabsf(jt[0]) > 0.05f || fabsf(jt[1]) > 0.05f)) { int32_t ix = *(int32_t *)(g_base + 0xa210d10u + 4 * jset);   /* v65 */
                    if (ix >= 0 && ix <= 3) { const float *pm = (const float *)(arr + ix * 0x730 + 0x80); nl++;
                      logf_("jitter sign: upscaler jitter %.4f,%.4f px of %ux%u (2j/size %.7f,%.7f); the frame's projection [2] %.7f [6] %.7f [8] %.7f [9] %.7f [10] %.5f [11] %.5f [14] %.5f [15] %.5f [0] %.5f [5] %.5f",
                            jt[0], jt[1], rs[0], rs[1], jx, jy, pm[2], pm[6], pm[8], pm[9], pm[10], pm[11], pm[14], pm[15], pm[0], pm[5]); } } }
                if (ok0 && ok1) { if ((bs[jset] <= bs[1 - jset])) InterlockedIncrement64(&g_jit_older); else InterlockedIncrement64(&g_jit_newer); } }
            else InterlockedIncrement64(&g_jit_none);
        }
    }
    if (ok0 && ok1) {
        LONG64 gap = bs[0] > bs[1] ? bs[0] - bs[1] : bs[1] - bs[0]; InterlockedIncrement64(&g_pick_gap[gap > 3 ? 3 : gap]);
        int older = bs[0] <= bs[1] ? 0 : 1;
        LONG pk = g_pick;
        int nofit = older;   /* v24: no jitter found: the set whose pose comes next in order (run 23: "older" gave +0/+2 steps) */
        if (g_last_pick_seq) { if (bs[0] == g_last_pick_seq + 1) nofit = 0; else if (bs[1] == g_last_pick_seq + 1) nofit = 1;
            else if (bs[older] <= g_last_pick_seq && bs[1 - older] > g_last_pick_seq) nofit = 1 - older; }
        pick = pk == 0 ? older : pk == 1 ? 1 - older : pk == 2 ? (bd[0] >= bd[1] ? 0 : 1) : (jset >= 0 ? jset : nofit);
    } else if (ok0 || ok1) { pick = ok0 ? 0 : 1; InterlockedIncrement64(&g_pick_one); }
    if (pick >= 0) {
        int ri = bi[pick]; LONG64 rs = bs[pick];
        {   /* v23: frames come one after another. Run 22 showed many poses fitting a frame equally (fits within 0.00001:
               head steady in the world while the body or car turns), and the best of them was often one from 7-14 frames
               back: the shift-and-back hitch. Now: the earliest pose after the last one used (up to 3 on) that fits within
               0.8 deg of the best, else the best */
            LONG64 last = g_last_pick_seq; int32_t idx = *(int32_t *)(g_base + 0xa210d10u + 4 * pick);
            if (last && idx >= 0 && idx <= 3) {
                const float *f = (const float *)(arr + idx * 0x730 + 0xe0); float n = sqrtf(f[0]*f[0] + f[1]*f[1] + f[2]*f[2]);
                int wi = -1; LONG64 ws = 0;
                for (LONG64 want = last + 1; want <= last + 3 && wi < 0 && n > 1e-3f; want++)
                    for (int i = 0; i < 16; i++) { posering_t *r = &g_ring[i]; if (r->seq != want) continue;
                        float dd = -(f[0]*r->fwd[0] + f[1]*r->fwd[1] + f[2]*r->fwd[2]) / n;
                        if (dd > 0.9995f && dd >= bd[pick] - 1e-4f) { wi = i; ws = want; } break; }
                if (wi >= 0) { if (ws != rs) InterlockedIncrement64(&g_cont_used); ri = wi; rs = ws; }
            }
            if (g_last_pick_seq && rs != g_last_pick_seq + 1) { InterlockedIncrement64(&g_seq_jump);
                static uint64_t lt; static int nl; uint64_t now = GetTickCount64(); if (now - lt > 1000) { lt = now; nl = 0; }
                if (nl++ < 4) logf_("hitch log: head pose step %+lld frames (jitter set %d, pick %d, sets %lld/%lld, fit %.6f/%.6f)",
                    rs - g_last_pick_seq, jset, pick, bs[0], bs[1], bd[0], bd[1]); }
            g_last_pick_seq = rs;
        }
        {   /* v37 AER: this frame's eye. The drawn viewport's camera position (+0xf0) should be the published one we moved.
               A pose one frame off would carry the other eye, so when the position does not fit, the ring entry at that
               position (if it also fits the direction) gives the eye and the pose */
            int ey = g_ring[ri].eye; int32_t idx = *(int32_t *)(g_base + 0xa210d10u + 4 * pick);
            if (ey >= 0 && idx >= 0 && idx <= 3) {
                const float *P = (const float *)(arr + idx * 0x730 + 0xf0), *Q = g_ring[ri].pos;
                const float *f = (const float *)(arr + idx * 0x730 + 0xe0); float fn = sqrtf(f[0]*f[0] + f[1]*f[1] + f[2]*f[2]);
                float dx = P[0] - Q[0], dy = P[1] - Q[1], dz = P[2] - Q[2], d0 = sqrtf(dx*dx + dy*dy + dz*dz);
                if (d0 < 0.012f) InterlockedIncrement64(&g_aer_posok);
                else { int b2 = -1; float bd2 = 1e9f;
                    for (int i = 0; i < 16 && fn > 1e-3f; i++) { posering_t *r = &g_ring[i]; LONG64 s = r->seq; if (!s || s < rs - 3 || s > rs + 3 || r->eye < 0) continue;
                        float ex = P[0] - r->pos[0], ey2 = P[1] - r->pos[1], ez = P[2] - r->pos[2], dd = sqrtf(ex*ex + ey2*ey2 + ez*ez);
                        float fit = -(f[0]*r->fwd[0] + f[1]*r->fwd[1] + f[2]*r->fwd[2]) / fn;
                        if (fit > 0.9995f && dd < bd2) { bd2 = dd; b2 = i; } }
                    if (b2 >= 0 && bd2 < 0.012f) { ey = g_ring[b2].eye; ri = b2; InterlockedIncrement64(&g_aer_posfix); }
                    else InterlockedIncrement64(&g_aer_posbad); }
                InterlockedAdd64(&g_aer_posmm, (LONG64)((d0 < 1.f ? d0 : 1.f) * 10000.f)); }
            g_present_eye = ey; }
        memcpy(g_present_pose, g_ring[ri].m, sizeof g_present_pose);
        g_present_pose_ok = 1; InterlockedIncrement64(&g_pose_matched); InterlockedIncrement64(&g_pose_row[5]);
        float a = acosf(bd[pick] > 1.f ? 1.f : bd[pick]) * 57295.78f; InterlockedAdd64(&g_pose_err_mdeg, (LONG64)a);
    } else { InterlockedIncrement64(&g_pose_missed); g_present_eye = -1; }
}
typedef HRESULT (STDMETHODCALLTYPE *present_t)(IDXGISwapChain *sc, UINT sync, UINT flags);
typedef HRESULT (STDMETHODCALLTYPE *present1_t)(IDXGISwapChain1 *sc, UINT sync, UINT flags, const DXGI_PRESENT_PARAMETERS *pp);
static present_t g_present_orig; static present1_t g_present1_orig;
static __thread int t_inpresent;
/* ---- v15 headset output ----
   Present thread: only copies the finished game picture into one of three textures (no waiting on SteamVR).
   VR thread: paces with SteamVR (WaitGetPoses), draws the newest copied picture into two headset-sized eye images
   with a small shader (area-filtered, black outside the screen), and submits them with the head pose the frame was
   drawn with. Between game frames it resubmits the same images, so SteamVR keeps the screen still in the world. */
/* v68: hand markers. A small dot shader of its own (so a compile failure here leaves the headset picture as it is):
   one dot per draw, the draw cut down to the dot's box by the scissor. a = centre x y (pixels), radius, rim width; b = colour */
static const char g_hm_hlsl[] =
"cbuffer C : register(b0) { float4 a; float4 b; float4 m0; float4 m1; float4 m2; float4 sh; float4 s0c; float4 s1c; };\n"
"float4 PSM(float4 p : SV_Position, float2 uv : TEXCOORD0) : SV_Target {\n"
"  float r = length(p.xy - a.xy);\n"
"  if (r > a.z) discard;\n"
"  float3 c = r > a.z - a.w ? float3(0.0, 0.0, 0.0) : b.rgb;\n"
"  return float4(c, 1.0); }\n";
static ID3D12PipelineState *g_hm_pso;
static const char g_hlsl_old[] =
"cbuffer C : register(b0) { float4 a; float4 b; float4 m0; float4 m1; float4 m2; float4 sh; float4 s0c; float4 s1c; };\n"
"Texture2D<float4> T0 : register(t0); Texture2D<float> T1 : register(t1); SamplerState S0 : register(s0); SamplerState S1 : register(s1);\n"
"void VS(uint id : SV_VertexID, out float4 p : SV_Position, out float2 uv : TEXCOORD0) {\n"
"  uv = float2((id << 1) & 2, id & 2); p = float4(uv * float2(2, -2) + float2(-1, 1), 0, 1); }\n"
"float4 PS(float4 p : SV_Position, float2 uv : TEXCOORD0) : SV_Target {\n"
"  float2 t = a.xy + uv * a.zw;\n"
"  float3 d = float3(t.x, -t.y, -1); float3 q = float3(dot(m0.xyz, d), dot(m1.xyz, d), dot(m2.xyz, d));\n"
"  if (q.z > -1e-4) return float4(0, 0, 0, 1);\n"
"  float2 tf = float2(q.x, -q.y) / -q.z; float2 g = tf * b.xy * 0.5 + 0.5;\n"
"  if (any(g < 0) || any(g > 1)) return float4(0, 0, 0, 1);\n"
"  float3 c = T0.SampleLevel(S0, g, 0).rgb;\n"
"  if (sh.z <= 0) return float4(c, 1);\n"
"  float3 n0 = T0.SampleLevel(S0, g + float2(sh.x, 0), 0).rgb, n1 = T0.SampleLevel(S0, g - float2(sh.x, 0), 0).rgb;\n"
"  float3 n2 = T0.SampleLevel(S0, g + float2(0, sh.y), 0).rgb, n3 = T0.SampleLevel(S0, g - float2(0, sh.y), 0).rgb;\n"
"  float3 mn = min(c, min(min(n0, n1), min(n2, n3))), mx = max(c, max(max(n0, n1), max(n2, n3)));\n"
"  float3 r = c + sh.z * (c - (n0 + n1 + n2 + n3) * 0.25) * 2.0;\n"
"  return float4(clamp(r, mn, mx), 1); }\n"
/* v35: one eye's picture from the eye's own position: march the eye's ray through the game's depth (inverse depth
   w = 1/distance is linear in the inverted depth value) from near to far; the first point at or behind the surface
   (refined by one secant step) gives the colour. Same frame and size as the game picture. */
"float WS(float2 q) { return T1.SampleLevel(S1, q, 0) * s0c.z + s0c.w; }\n"
/* v36: run 35 showed a streaky "frosted glass" fringe beside near edges, on the side only one eye sees: the ray passed
   behind the nearer object and was taken as hitting it. Now each crossing is narrowed to under a texel (8 halvings);
   a crossing where the ray lies well behind the surface is the edge of a nearer object, not a hit: the march goes on,
   and if nothing is hit the background just beside the edge fills the gap (a plain smear instead of streaks). */
"float4 PST(float4 p : SV_Position, float2 uv : TEXCOORD0) : SV_Target {\n"
"  float th = s0c.x, tv = s0c.y;\n"
"  if (b.w > 1.5) { float gr = saturate(sqrt(max(WS(uv), 0) * 0.5)); return float4(gr, gr, gr, 1); }\n"
"  float2 m = float2(uv.x * 2 - 1, uv.y * 2 - 1) * float2(th, tv);\n"
"  float2 kuv = float2(s1c.x + s1c.z * m.x, -s1c.y + s1c.z * m.y) / float2(2 * th, 2 * tv);\n"
"  int n = (int)b.z; float wmax = s1c.w, dw = wmax / (float)n;\n"
"  float wq = wmax, fq = wmax - WS(uv + kuv * wmax), hit = -1, fb = -1;\n"
"  if (fq <= 0) hit = wmax;\n"
"  [loop] for (int i = 1; i <= n && hit < 0; i++) {\n"
"    float w = wmax - dw * i; float f = w - WS(uv + kuv * w);\n"
"    if (fq > 0 && f <= 0) {\n"
"      float wf = wq, wbk = w, sbk = w - f;\n"
"      [loop] for (int k = 0; k < 8; k++) { float wm = 0.5 * (wf + wbk); float sm = WS(uv + kuv * wm); if (wm - sm > 0) wf = wm; else { wbk = wm; sbk = sm; } }\n"
"      if (sbk - wbk <= 0.08 * sbk + dw * 0.01) hit = wbk;\n"
"      else if (fb < 0) fb = wf; }\n"
"    wq = w; fq = f; }\n"
"  float2 q = uv + kuv * (hit >= 0 ? hit : (fb >= 0 ? fb : 0));\n"
"  if (hit < 0 && fb >= 0) q += kuv / max(length(kuv), 1e-6) * b.x * 2.0;\n"
"  return float4(T0.SampleLevel(S0, q, 0).rgb, 1); }\n";
/* v44: PS draws the HUD layer (T2) flat over the eye picture, shrunk toward the middle (s0c: 1/size, eye shift, on, opacity);
   PSC makes the scene without the HUD: final = scene * (1 - a) + ui (run 43), so scene = (final - ui) / (1 - a); where the
   UI is nearly opaque the scene is filled in from just beside it. Checked with glslang's HLSL front end. */
static const char g_hlsl[] =
"cbuffer C : register(b0) { float4 a; float4 b; float4 m0; float4 m1; float4 m2; float4 sh; float4 s0c; float4 s1c; };\n"
"Texture2D<float4> T0 : register(t0); Texture2D<float> T1 : register(t1); Texture2D<float4> T2 : register(t2); Texture2D<float4> T3 : register(t3); SamplerState S0 : register(s0); SamplerState S1 : register(s1);\n"
"void VS(uint id : SV_VertexID, out float4 p : SV_Position, out float2 uv : TEXCOORD0) {\n"
"  uv = float2((id << 1) & 2, id & 2); p = float4(uv * float2(2, -2) + float2(-1, 1), 0, 1); }\n"
"float4 PS(float4 p : SV_Position, float2 uv : TEXCOORD0) : SV_Target {\n"
"  float2 t = a.xy + uv * a.zw;\n"
"  float3 d = float3(t.x, -t.y, -1); float3 q = float3(dot(m0.xyz, d), dot(m1.xyz, d), dot(m2.xyz, d));\n"
"  if (q.z > -1e-4) return float4(0, 0, 0, 1);\n"
"  float2 tf = float2(q.x, -q.y) / -q.z; float2 g = tf * b.xy * 0.5 + 0.5;\n"
"  if (any(g < 0) || any(g > 1)) return float4(0, 0, 0, 1);\n"
"  float3 c = T0.SampleLevel(S0, g, 0).rgb;\n"
"  if (sh.z > 0) {\n"
"    float3 n0 = T0.SampleLevel(S0, g + float2(sh.x, 0), 0).rgb, n1 = T0.SampleLevel(S0, g - float2(sh.x, 0), 0).rgb;\n"
"    float3 n2 = T0.SampleLevel(S0, g + float2(0, sh.y), 0).rgb, n3 = T0.SampleLevel(S0, g - float2(0, sh.y), 0).rgb;\n"
"    float3 mn = min(c, min(min(n0, n1), min(n2, n3))), mx = max(c, max(max(n0, n1), max(n2, n3)));\n"
"    float3 r = c + sh.z * (c - (n0 + n1 + n2 + n3) * 0.25) * 2.0;\n"
"    c = clamp(r, mn, mx); }\n"
"  if (s0c.z > 0.5) {\n"
"    float2 hu = (float2(g.x + s0c.y, g.y) - 0.5) * float2(s0c.x, s0c.x * (s1c.x > 0.01 ? s1c.x : 1.0)) + 0.5;\n"
"    if (hu.x > 0 && hu.x < 1 && hu.y > 0 && hu.y < 1) {\n"
"      float2 o = b.zw * s0c.x * 0.25;\n"
"      float4 h = (T2.SampleLevel(S0, hu + o, 0) + T2.SampleLevel(S0, hu - o, 0) + T2.SampleLevel(S0, hu + float2(o.x, -o.y), 0) + T2.SampleLevel(S0, hu + float2(-o.x, o.y), 0)) * 0.25;\n"
"      if (s1c.y > 0) { float2 e = saturate((float2(s1c.y, s1c.z) - abs(hu - 0.5)) * 100.0); h *= 1 - e.x * e.y; }\n"
"      c = h.rgb * s0c.w + c * (1 - h.a * s0c.w); }\n"
"    if (s1c.w > 0.5) { float2 h2 = float2(g.x + s0c.y, g.y); float2 e2 = saturate((float2(s1c.y, s1c.z) - abs(h2 - 0.5)) * 100.0); float k2 = e2.x * e2.y;\n"
"      if (k2 > 0) { float4 hh = T2.SampleLevel(S0, h2, 0) * k2; c = hh.rgb * s0c.w + c * (1 - hh.a * s0c.w); } } }\n"
"  return float4(c, 1); }\n"
/* v65: sh.zw = the upscaler's jitter of this depth copy in depth uv: the texel at centre c holds the scene at c - jitter,
   so the scene at q is looked up at q + jitter (0 with the old fill and in the small-map pass) */
"float WS(float2 q) { return T1.SampleLevel(S1, q + sh.zw, 0) * s0c.z + s0c.w; }\n"
/* v61: the middle of the HUD (true size, m0.xy = half width / half height) drawn over one eye's picture as flat pieces.
   PSH (a small map, 1/8 size, made once per picture): per 8x8 block of the HUD layer the sum of its alpha and of alpha * w^4,
   w = the nearness (1 / metres) of the scene behind each HUD pixel. HS(p) adds the map up over a box of +-64 px around p
   (soft border, so it changes smoothly with p): D = (sum a w^4 / sum a)^(1/4) = ONE nearness for a HUD piece that fits in
   the box, whatever the scene behind it does (edges, slanted walls), leaning to the nearest thing behind the piece.
   The eye sees the piece's pixel p at uv = p - kuv * D(p): solved by two steps of p = uv + kuv * D(p).
   D is limited (m2.x) so a piece never moves further than the box reaches; m1.zw = that furthest move. */
"#ifdef MID\n"
"float4 PSH(float4 p : SV_Position, float2 uv : TEXCOORD0) : SV_Target {\n"
"  float sa = 0, sw = 0;\n"
"  [loop] for (int j = 0; j < 4; j++) { [loop] for (int i = 0; i < 4; i++) {\n"
"    float2 q = uv + (float2((float)i, (float)j) * 2.0 - 3.0) * b.xy;\n"
"    float al = T2.SampleLevel(S0, q, 0).a;\n"
"    if (al > 0) { float w = clamp(WS(q), 0, s1c.w); float w2 = w * w; sa += al; sw += al * w2 * w2; } } }\n"
"  return float4(sw, sa, 0, 1); }\n"
"float2 HS(float2 p) {\n"
"  float2 t = p * m1.xy; float2 c0 = floor(t * 0.5 + 0.5) * 2.0; float2 s = float2(0, 0);\n"
"  [loop] for (int j = -4; j <= 4; j++) { [loop] for (int i = -4; i <= 4; i++) {\n"
"    float2 c = c0 + float2((float)i, (float)j) * 2.0;\n"
"    float2 wg = saturate((8.0 - abs(c - t)) * 0.5 + 0.5);\n"
"    s += T3.SampleLevel(S0, c / m1.xy, 0).xy * (wg.x * wg.y); } }\n"
"  return s; }\n"
"float3 HM(float2 uv, float2 kuv, float3 col) {\n"
"  float2 d0 = abs(uv - 0.5) - m0.xy;\n"
"  if (d0.x > m1.z || d0.y > m1.w) return col;\n"
"  float2 s = HS(uv);\n"
"  if (s.y <= 0) return col;\n"
"  float2 p = uv + kuv * min(sqrt(sqrt(s.x / s.y)), m2.x);\n"
"  s = HS(p);\n"
"  if (s.y > 0) p = uv + kuv * min(sqrt(sqrt(s.x / s.y)), m2.x);\n"
"  float2 e = saturate((m0.xy - abs(p - 0.5)) * 100.0); float k = e.x * e.y;\n"
"  if (k <= 0) return col;\n"
"  float4 h = T2.SampleLevel(S0, p, 0) * (k * m0.w);\n"
"  return h.rgb + col * (1 - h.a); }\n"
"#endif\n"
"float4 PST(float4 p : SV_Position, float2 uv : TEXCOORD0) : SV_Target {\n"
"  float th = s0c.x, tv = s0c.y;\n"
"  if (b.w > 1.5) { float gr = saturate(sqrt(max(WS(uv), 0) * 0.5)); return float4(gr, gr, gr, 1); }\n"
"  float2 m = float2(uv.x * 2 - 1, uv.y * 2 - 1) * float2(th, tv);\n"
"  float2 kuv = float2(s1c.x + s1c.z * m.x, -s1c.y + s1c.z * m.y) / float2(2 * th, 2 * tv);\n"
"  int n = (int)b.z; float wmax = s1c.w, dw = wmax / (float)n;\n"
"  float wq = wmax, fq = wmax - WS(uv + kuv * wmax), hit = -1, fb = -1;\n"
"  if (fq <= 0) hit = wmax;\n"
"  [loop] for (int i = 1; i <= n && hit < 0; i++) {\n"
"    float w = wmax - dw * i; float f = w - WS(uv + kuv * w);\n"
"    if (fq > 0 && f <= 0) {\n"
"      float wf = wq, wbk = w, sbk = w - f;\n"
"      [loop] for (int k = 0; k < 8; k++) { float wm = 0.5 * (wf + wbk); float sm = WS(uv + kuv * wm); if (wm - sm > 0) wf = wm; else { wbk = wm; sbk = sm; } }\n"
"      if (sbk - wbk <= (sh.y > 0 ? sh.y : 0.08) * sbk + dw * 0.01) hit = wbk;\n"
"      else if (fb < 0) fb = wf; }\n"
"    wq = w; fq = f; }\n"
"  float2 q = uv + kuv * (hit >= 0 ? hit : (fb >= 0 ? fb : 0));\n"
/* v65 (the tester, run 36: the strip beside near things is a smear): a pixel of the strip only this eye sees used to take the one
   background texel beside the edge (ex), so every row of the strip was one colour. Now the background beside the edge is
   carried on into the strip, mirrored about the edge: a pixel t deep in the strip takes the background t beyond the edge
   (t = how much nearer the edge crossing is than the background there, in shift), pulled back if that lands on something
   nearer, and softened along the row the deeper it sits (at most 4 depth texels each way) */
"  float3 col;\n"
"  if (hit < 0 && fb >= 0) {\n"
"    float kl = max(length(kuv), 1e-6); float2 dir = kuv / kl;\n"
"    float2 ex = q + dir * b.x * 2.0;\n"
"    if (sh.x > 0.5) {\n"
"      float wb = WS(ex); float t = max(fb - wb, 0);\n"
"      float2 q2 = ex + kuv * t;\n"
"      [loop] for (int r = 0; r < 3; r++) { if (WS(q2) > wb * 1.08 + dw * 0.01) { t *= 0.5; q2 = ex + kuv * t; } }\n"
"      float2 bl = dir * min(kl * t * 0.12, b.x * 4.0);\n"
"      col = (T0.SampleLevel(S0, q2 - bl, 0).rgb + T0.SampleLevel(S0, q2 - bl * 0.5, 0).rgb + T0.SampleLevel(S0, q2, 0).rgb\n"
"           + T0.SampleLevel(S0, q2 + bl * 0.5, 0).rgb + T0.SampleLevel(S0, q2 + bl, 0).rgb) * 0.2; }\n"
"    else col = T0.SampleLevel(S0, ex, 0).rgb; }\n"
"  else col = T0.SampleLevel(S0, q, 0).rgb;\n"
"#ifdef MID\n"
"  if (m0.z > 0.5) col = HM(uv, kuv, col);\n"
"#endif\n"
"  return float4(col, 1); }\n"
"float4 PSC(float4 p : SV_Position, float2 uv : TEXCOORD0) : SV_Target {\n"
"  float4 u = T2.SampleLevel(S1, uv, 0); float3 f = T0.SampleLevel(S1, uv, 0).rgb;\n"
"  if (u.a < 0.002) return float4(f, 1);\n"
"  float lw = 0; if (s0c.x > 0) { float2 e = saturate((float2(s0c.x, s0c.y) - abs(uv - 0.5)) * 100.0); lw = e.x * e.y; }\n"
"  if (lw > 0.999) return float4(f, 1);\n"
"  float k = 1 - u.a, kc = max(k - 0.03, 0);\n"
"  float3 acc = kc * (f - u.rgb); float ws = kc * k;\n"
"  if (u.a > 0.8) {\n"
"    float s = saturate((u.a - 0.8) * 10.0);\n"
"    [loop] for (int rg = 0; rg < 4; rg++) {\n"
"      if (rg > 0 && ws > 0.5) break;\n"
"      float rr = rg == 0 ? 7.0 : (rg == 1 ? 20.0 : (rg == 2 ? 56.0 : 150.0)); float wr = s / (float)(1 << rg);\n"
"      [loop] for (int i = 0; i < 8; i++) {\n"
"        float an = (float)i * 0.7853982 + (float)rg * 0.3926991;\n"
"        float2 q = uv + float2(cos(an), sin(an)) * rr * sh.xy;\n"
"        float4 ui = T2.SampleLevel(S1, q, 0); float3 fi = T0.SampleLevel(S1, q, 0).rgb;\n"
"        float ki = 1 - ui.a, kci = wr * max(ki - 0.03, 0);\n"
"        acc += kci * (fi - ui.rgb); ws += kci * ki; } } }\n"
"  return float4(lerp(saturate(acc / (ws + 0.0005)), f, lw), 1); }\n";
static struct {
    ID3D12Device *dev; ID3D12CommandQueue *q; DXGI_FORMAT fmt; UINT bw, bh; void *sc; int ok, failed;
    /* present side */
    ID3D12CommandAllocator *palloc[3]; ID3D12GraphicsCommandList *pcl; ID3D12Fence *pfence; UINT64 pfval[3], pnext; int pframe;
    ID3D12Resource *src[3]; float srcpose[3][12]; int srcposeok[3]; LONG64 srcseq[3]; float srcvfov[3]; float srczm[3]; float srcasp[3]; int srcaim[3]; uint64_t srcms[3];
    CRITICAL_SECTION lk; int latest, vrusing; LONG64 seq; UINT64 srcfv[3], vread[3]; ID3D12CommandQueue *vq;
    /* VR side */
    ID3D12CommandAllocator *valloc[3]; ID3D12GraphicsCommandList *vcl; ID3D12Fence *vfence; UINT64 vfval[3], vnext; int vframe; HANDLE vev;
    ID3D12Resource *eye[3][2]; ID3D12DescriptorHeap *rtvh, *srvh; UINT rtvinc, srvinc;
    ID3D12RootSignature *rs; ID3D12PipelineState *pso; UINT ew, eh; float L[2], R[2], T[2], B[2];
    float vfov; float cand; uint64_t cand_t;
    LONG64 copies, skips, renders, submits, errs, busy, waiterr; int lasterr;
    LONG64 reaims, bigaim; double aimsum; float aimmax;   /* v22 edge fill stats */
    LONG64 predn; double predres; int inmenu;   /* v23 */
    int srcds[3], srcmenu[3]; LONG64 srcdgen[3]; ID3D12Resource *st[2]; ID3D12PipelineState *psost;   /* v35: depth slot per picture, 3D eye pictures */
    ID3D12QueryHeap *tsq; ID3D12Resource *tsrb; UINT64 *tsmap; UINT64 tsfreq; int tsok[3]; double stms; LONG64 stn;   /* v36: GPU time of the 3D pass */
    int srceye[3], stok; LONG64 aernew[2], aertwice, aernoeye, aermono;   /* v37 AER: eye per picture; held eye pictures made; stats */
    ID3D12Resource *hdrb[2]; unsigned char *hdmap[2]; UINT hdrp; UINT64 hdn; uint64_t hdms;   /* v63: the small map read back (one picture late) to tell a full-screen menu from the HUD */
    ID3D12PipelineState *psohd; ID3D12Resource *hd; UINT hdw, hdh;   /* v61: the small map of the HUD's nearness (1/8 size), made per picture for the lined-up HUD's middle */
    ID3D12PipelineState *psoc; ID3D12Resource *cln, *hud; volatile LONG hudok; int srcui[3]; LONG64 srcugen[3];   /* v44: scene without the HUD, the HUD for the eye pass, HUD copy per picture */
} O;
static int out_pipeline(void) {
    HMODULE dc = LoadLibraryA("d3dcompiler_47.dll");
    typedef HRESULT (WINAPI *compile_t)(const void *, SIZE_T, const char *, const void *, void *, const char *, const char *, UINT, UINT, ID3DBlob **, ID3DBlob **);
    compile_t comp = dc ? (compile_t)GetProcAddress(dc, "D3DCompile") : 0;
    typedef HRESULT (WINAPI *ser_t)(const D3D12_ROOT_SIGNATURE_DESC *, D3D_ROOT_SIGNATURE_VERSION, ID3DBlob **, ID3DBlob **);
    HMODULE d3d = GetModuleHandleA("d3d12.dll"); if (!d3d) d3d = LoadLibraryA("d3d12.dll");
    ser_t ser = d3d ? (ser_t)GetProcAddress(d3d, "D3D12SerializeRootSignature") : 0;
    if (!comp || !ser) { logf_("headset output: shader compiler or root signature function missing"); return 0; }
    ID3DBlob *vs = 0, *ps = 0, *pst = 0, *psc = 0, *psh = 0, *er = 0, *rsb = 0; int ok = 0, midsh = 0;
    static const struct { const char *n, *d; } middef[2] = { { "MID", "1" }, { 0, 0 } };   /* v61: D3D_SHADER_MACRO list */
    const char *src = g_hlsl; SIZE_T sl = sizeof g_hlsl - 1; int newsh = 1;
    if (FAILED(comp(src, sl, "vrprobe", 0, 0, "VS", "vs_5_0", 1u << 15, 0, &vs, &er)) ||
        FAILED(comp(src, sl, "vrprobe", 0, 0, "PS", "ps_5_0", 1u << 15, 0, &ps, &er))) {
        /* v44: the new shader cannot be compiled before it reaches this PC: on any error the v43 shader is used */
        logf_("HUD layer: the v44 headset shader did not compile, so the HUD stays in the game picture as in v43: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?");
        if (er) { ID3D10Blob_Release(er); er = 0; } if (vs) { ID3D10Blob_Release(vs); vs = 0; } if (ps) { ID3D10Blob_Release(ps); ps = 0; }
        src = g_hlsl_old; sl = sizeof g_hlsl_old - 1; newsh = 0;
        if (FAILED(comp(src, sl, "vrprobe", 0, 0, "VS", "vs_5_0", 1u << 15, 0, &vs, &er)) ||
            FAILED(comp(src, sl, "vrprobe", 0, 0, "PS", "ps_5_0", 1u << 15, 0, &ps, &er))) {
            logf_("headset output: shader compile failed: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); goto done; } }
    if (er) { ID3D10Blob_Release(er); er = 0; }
    /* v61: the eye shader with the HUD's middle in it first; if this PC's compiler refuses it, the eye shader as it was in v60 (3D works, the middle is drawn flat) */
    if (newsh) { if (SUCCEEDED(comp(src, sl, "vrprobe", middef, 0, "PST", "ps_5_0", 1u << 15, 0, &pst, &er)) && pst) {
            if (er) { ID3D10Blob_Release(er); er = 0; }
            if (SUCCEEDED(comp(src, sl, "vrprobe", middef, 0, "PSH", "ps_5_0", 1u << 15, 0, &psh, &er)) && psh) midsh = 1;
            else { logf_("HUD middle: the small-map shader did not compile: the middle of the HUD is drawn flat: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); psh = 0;
                   ID3D10Blob_Release(pst); pst = 0; } }
        else { logf_("HUD middle: the eye shader with the HUD's middle did not compile: the middle of the HUD is drawn flat: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); pst = 0; }
        if (er) { ID3D10Blob_Release(er); er = 0; } }
    if (!pst && FAILED(comp(src, sl, "vrprobe", 0, 0, "PST", "ps_5_0", 1u << 15, 0, &pst, &er))) {   /* v35: 3D off, mono still works */
        logf_("3D depth: eye shader compile failed (3D off, mono works): %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); pst = 0; }
    if (er) { ID3D10Blob_Release(er); er = 0; }
    if (newsh && FAILED(comp(src, sl, "vrprobe", 0, 0, "PSC", "ps_5_0", 1u << 15, 0, &psc, &er))) {
        logf_("HUD layer: the HUD-removal shader did not compile, so the HUD stays in the game picture: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); psc = 0; }
    logf_("headset output: shaders compiled (%s%s%s%s)", newsh ? "v44" : "v43 fallback", pst ? ", 3D" : ", no 3D", psc ? ", HUD layer" : ", no HUD layer", midsh ? ", HUD middle in 3D" : ", HUD middle flat");
    D3D12_ROOT_PARAMETER rp[4]; memset(rp, 0, sizeof rp);
    rp[0].ParameterType = D3D12_ROOT_PARAMETER_TYPE_32BIT_CONSTANTS; rp[0].Constants.Num32BitValues = 32; rp[0].ShaderVisibility = D3D12_SHADER_VISIBILITY_PIXEL;
    D3D12_DESCRIPTOR_RANGE rg[3]; memset(rg, 0, sizeof rg);   /* v44: t2 = the HUD layer */
    for (int i = 0; i < 3; i++) { rg[i].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_SRV; rg[i].NumDescriptors = 1; rg[i].BaseShaderRegister = (UINT)i; }
    rg[2].NumDescriptors = 2;   /* v61: t3 = the small map, the view right after the HUD's (15 after 14) */
    for (int i = 1; i < 4; i++) { rp[i].ParameterType = D3D12_ROOT_PARAMETER_TYPE_DESCRIPTOR_TABLE; rp[i].DescriptorTable.NumDescriptorRanges = 1; rp[i].DescriptorTable.pDescriptorRanges = &rg[i - 1]; rp[i].ShaderVisibility = D3D12_SHADER_VISIBILITY_PIXEL; }
    D3D12_STATIC_SAMPLER_DESC ss[2]; memset(ss, 0, sizeof ss);
    for (int i = 0; i < 2; i++) { ss[i].Filter = i ? D3D12_FILTER_MIN_MAG_MIP_POINT : D3D12_FILTER_MIN_MAG_MIP_LINEAR; ss[i].AddressU = ss[i].AddressV = ss[i].AddressW = D3D12_TEXTURE_ADDRESS_MODE_CLAMP;
        ss[i].MaxLOD = 1000.f; ss[i].ShaderVisibility = D3D12_SHADER_VISIBILITY_PIXEL; ss[i].ComparisonFunc = D3D12_COMPARISON_FUNC_NEVER; ss[i].ShaderRegister = i; }
    D3D12_ROOT_SIGNATURE_DESC rsd; memset(&rsd, 0, sizeof rsd); rsd.NumParameters = 4; rsd.pParameters = rp; rsd.NumStaticSamplers = 2; rsd.pStaticSamplers = ss;
    if (er) { ID3D10Blob_Release(er); er = 0; }
    if (FAILED(ser(&rsd, D3D_ROOT_SIGNATURE_VERSION_1, &rsb, &er))) { logf_("headset output: root signature failed: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); goto done; }
    if (FAILED(ID3D12Device_CreateRootSignature(O.dev, 0, ID3D10Blob_GetBufferPointer(rsb), ID3D10Blob_GetBufferSize(rsb), &IID_ID3D12RootSignature, (void **)&O.rs))) { logf_("headset output: CreateRootSignature failed"); goto done; }
    D3D12_GRAPHICS_PIPELINE_STATE_DESC pd; memset(&pd, 0, sizeof pd);
    pd.pRootSignature = O.rs;
    pd.VS.pShaderBytecode = ID3D10Blob_GetBufferPointer(vs); pd.VS.BytecodeLength = ID3D10Blob_GetBufferSize(vs);
    pd.PS.pShaderBytecode = ID3D10Blob_GetBufferPointer(ps); pd.PS.BytecodeLength = ID3D10Blob_GetBufferSize(ps);
    pd.BlendState.RenderTarget[0].RenderTargetWriteMask = D3D12_COLOR_WRITE_ENABLE_ALL;
    pd.SampleMask = 0xffffffffu;
    pd.RasterizerState.FillMode = D3D12_FILL_MODE_SOLID; pd.RasterizerState.CullMode = D3D12_CULL_MODE_NONE; pd.RasterizerState.DepthClipEnable = TRUE;
    pd.PrimitiveTopologyType = D3D12_PRIMITIVE_TOPOLOGY_TYPE_TRIANGLE; pd.NumRenderTargets = 1; pd.RTVFormats[0] = O.fmt; pd.SampleDesc.Count = 1;
    HRESULT hr = ID3D12Device_CreateGraphicsPipelineState(O.dev, &pd, &IID_ID3D12PipelineState, (void **)&O.pso);
    if (FAILED(hr)) { logf_("headset output: pipeline failed 0x%lx (format %d)", hr, (int)O.fmt); goto done; }
    if (pst) { pd.PS.pShaderBytecode = ID3D10Blob_GetBufferPointer(pst); pd.PS.BytecodeLength = ID3D10Blob_GetBufferSize(pst);
        hr = ID3D12Device_CreateGraphicsPipelineState(O.dev, &pd, &IID_ID3D12PipelineState, (void **)&O.psost);
        if (FAILED(hr)) { logf_("3D depth: eye pipeline failed 0x%lx: 3D off", hr); O.psost = 0; } }
    if (psc) { pd.PS.pShaderBytecode = ID3D10Blob_GetBufferPointer(psc); pd.PS.BytecodeLength = ID3D10Blob_GetBufferSize(psc);
        hr = ID3D12Device_CreateGraphicsPipelineState(O.dev, &pd, &IID_ID3D12PipelineState, (void **)&O.psoc);
        if (FAILED(hr)) { logf_("HUD layer: HUD-removal pipeline failed 0x%lx: the HUD stays in the game picture", hr); O.psoc = 0; } }
    if (midsh && psh && O.psost && O.psoc) { pd.PS.pShaderBytecode = ID3D10Blob_GetBufferPointer(psh); pd.PS.BytecodeLength = ID3D10Blob_GetBufferSize(psh); pd.RTVFormats[0] = DXGI_FORMAT_R16G16B16A16_FLOAT;
        hr = ID3D12Device_CreateGraphicsPipelineState(O.dev, &pd, &IID_ID3D12PipelineState, (void **)&O.psohd);
        if (FAILED(hr)) { logf_("HUD middle: small-map pipeline failed 0x%lx: the middle of the HUD is drawn flat", hr); O.psohd = 0; } }
    {   /* v68: the hand marker pipeline */
        ID3DBlob *psm = 0; if (er) { ID3D10Blob_Release(er); er = 0; }
        if (SUCCEEDED(comp(g_hm_hlsl, sizeof g_hm_hlsl - 1, "vrprobe-hm", 0, 0, "PSM", "ps_5_0", 1u << 15, 0, &psm, &er)) && psm) {
            pd.PS.pShaderBytecode = ID3D10Blob_GetBufferPointer(psm); pd.PS.BytecodeLength = ID3D10Blob_GetBufferSize(psm); pd.RTVFormats[0] = O.fmt;
            hr = ID3D12Device_CreateGraphicsPipelineState(O.dev, &pd, &IID_ID3D12PipelineState, (void **)&g_hm_pso);
            if (FAILED(hr)) { logf_("hand markers: pipeline failed 0x%lx: no markers (the controllers still work as a gamepad)", hr); g_hm_pso = 0; }
            else logf_("hand markers: marker shader ready");
            ID3D10Blob_Release(psm); }
        else logf_("hand markers: the marker shader did not compile: no markers (the controllers still work as a gamepad): %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?");
    }
    ok = 1;
done:
    if (vs) ID3D10Blob_Release(vs); if (ps) ID3D10Blob_Release(ps); if (pst) ID3D10Blob_Release(pst); if (psc) ID3D10Blob_Release(psc); if (psh) ID3D10Blob_Release(psh); if (er) ID3D10Blob_Release(er); if (rsb) ID3D10Blob_Release(rsb);
    return ok;
}
static ID3D12Resource *mk_tex(UINT w, UINT h, DXGI_FORMAT f, int rt) {
    D3D12_HEAP_PROPERTIES hp; memset(&hp, 0, sizeof hp); hp.Type = D3D12_HEAP_TYPE_DEFAULT;
    D3D12_RESOURCE_DESC rd; memset(&rd, 0, sizeof rd);
    rd.Dimension = D3D12_RESOURCE_DIMENSION_TEXTURE2D; rd.Width = w; rd.Height = h; rd.DepthOrArraySize = 1; rd.MipLevels = 1;
    rd.Format = f; rd.SampleDesc.Count = 1; rd.Layout = D3D12_TEXTURE_LAYOUT_UNKNOWN; rd.Flags = rt ? D3D12_RESOURCE_FLAG_ALLOW_RENDER_TARGET : D3D12_RESOURCE_FLAG_NONE;
    ID3D12Resource *r = 0;
    HRESULT hr = ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &rd, D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE, 0, &IID_ID3D12Resource, (void **)&r);
    if (FAILED(hr)) { logf_("headset output: texture %ux%u format %d failed (0x%lx)", w, h, (int)f, hr); return 0; }
    return r;
}
/* ---- v35: 3D depth ----
   LarpCity runs the game's upscale through NVIDIA DLSS (NGX EvaluateFeature) with the real D3D12 command list. Our
   hook records a small compute copy of the game's depth (read as a shader resource, the state DLSS needs anyway) into
   one of four R32F textures right before DLSS runs; the ExecuteCommandLists hook signals our fence on whichever queue
   runs that list. Each copied game picture carries the depth of its frame; the VR thread draws one picture per eye
   from the eye's own position (SteamVR's eye offsets) by marching the eye's ray through that depth. */
#define DSLOTS 4
static const char g_cs_hlsl[] =
"Texture2D<float> D : register(t0); RWTexture2D<float> U : register(u0);\n"
"[numthreads(8, 8, 1)] void CS(uint3 i : SV_DispatchThreadID) { U[i.xy] = D.Load(int3(i.xy, 0)); }\n"
/* v65: the same copy, each texel taking the nearest (largest: the game's depth is 1 at the near plane) of itself and its 8
   neighbours, so a near thing's depth reaches one texel past its outline and all of its soft colour edge moves with it.
   A read outside the picture gives 0 = far, which never wins */
"[numthreads(8, 8, 1)] void CSD(uint3 i : SV_DispatchThreadID) { int3 c = int3(i.xy, 0); float m = D.Load(c);\n"
"  m = max(m, D.Load(c, int2(-1, -1))); m = max(m, D.Load(c, int2(0, -1))); m = max(m, D.Load(c, int2(1, -1)));\n"
"  m = max(m, D.Load(c, int2(-1, 0))); m = max(m, D.Load(c, int2(1, 0)));\n"
"  m = max(m, D.Load(c, int2(-1, 1))); m = max(m, D.Load(c, int2(0, 1))); m = max(m, D.Load(c, int2(1, 1)));\n"
"  U[i.xy] = m; }\n";
static struct {
    int ready, failed, made, srvi, devok; ID3D12RootSignature *rs; ID3D12PipelineState *pso; ID3D12DescriptorHeap *heap; UINT inc;
    ID3D12Resource *slot[DSLOTS]; UINT w, h; void *srcres; ID3D12Fence *fence; UINT64 fnext;
    SRWLOCK lk; volatile LONG npend;
    ID3D12GraphicsCommandList *pend[DSLOTS]; uint64_t pendms[DSLOTS];
    int resizing; uint64_t resizems, capms[DSLOTS]; ID3D12Resource *old[32]; uint64_t oldms[32]; volatile LONG64 resizes, stale;   /* v52 */
    UINT64 sig[DSLOTS], rd[DSLOTS]; LONG64 gen[DSLOTS], gennext; float nearp[DSLOTS], farp[DSLOTS];
    ID3D12PipelineState *pso2; float jx[DSLOTS], jy[DSLOTS]; volatile LONG64 wides;   /* v65: the widening copy; each copy's jitter; widened copies made */
    int latest, vrusing;
    volatile LONG64 caps, inside, outside, skipped, sigs, lost, nores, notready, stpass, nodepth; ID3D12CommandQueue *lastq;
} DC = { .lk = SRWLOCK_INIT, .latest = -1, .vrusing = -1 };
static int dc_pipeline(void) {   /* present thread, at headset output setup: the copy shader, its heap and our fence */
    HMODULE dcm = LoadLibraryA("d3dcompiler_47.dll");
    typedef HRESULT (WINAPI *compile_t)(const void *, SIZE_T, const char *, const void *, void *, const char *, const char *, UINT, UINT, ID3DBlob **, ID3DBlob **);
    compile_t comp = dcm ? (compile_t)GetProcAddress(dcm, "D3DCompile") : 0;
    typedef HRESULT (WINAPI *ser_t)(const D3D12_ROOT_SIGNATURE_DESC *, D3D_ROOT_SIGNATURE_VERSION, ID3DBlob **, ID3DBlob **);
    HMODULE d3d = GetModuleHandleA("d3d12.dll"); ser_t ser = d3d ? (ser_t)GetProcAddress(d3d, "D3D12SerializeRootSignature") : 0;
    if (!comp || !ser || !O.psost) { logf_("3D depth: no compiler or no eye pipeline: 3D off"); return 0; }
    ID3DBlob *cs = 0, *er = 0, *rsb = 0; int ok = 0;
    if (FAILED(comp(g_cs_hlsl, sizeof g_cs_hlsl - 1, "vrprobe_depth", 0, 0, "CS", "cs_5_0", 1u << 15, 0, &cs, &er))) {
        logf_("3D depth: copy shader failed: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); goto done; }
    D3D12_DESCRIPTOR_RANGE rg[2]; memset(rg, 0, sizeof rg); rg[0].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_SRV; rg[1].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_UAV; rg[0].NumDescriptors = rg[1].NumDescriptors = 1;
    D3D12_ROOT_PARAMETER rp[2]; memset(rp, 0, sizeof rp);
    for (int i = 0; i < 2; i++) { rp[i].ParameterType = D3D12_ROOT_PARAMETER_TYPE_DESCRIPTOR_TABLE; rp[i].DescriptorTable.NumDescriptorRanges = 1; rp[i].DescriptorTable.pDescriptorRanges = &rg[i]; rp[i].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL; }
    D3D12_ROOT_SIGNATURE_DESC rsd; memset(&rsd, 0, sizeof rsd); rsd.NumParameters = 2; rsd.pParameters = rp;
    if (er) { ID3D10Blob_Release(er); er = 0; }
    if (FAILED(ser(&rsd, D3D_ROOT_SIGNATURE_VERSION_1, &rsb, &er)) ||
        FAILED(ID3D12Device_CreateRootSignature(O.dev, 0, ID3D10Blob_GetBufferPointer(rsb), ID3D10Blob_GetBufferSize(rsb), &IID_ID3D12RootSignature, (void **)&DC.rs))) { logf_("3D depth: copy root signature failed"); goto done; }
    D3D12_COMPUTE_PIPELINE_STATE_DESC cd; memset(&cd, 0, sizeof cd); cd.pRootSignature = DC.rs;
    cd.CS.pShaderBytecode = ID3D10Blob_GetBufferPointer(cs); cd.CS.BytecodeLength = ID3D10Blob_GetBufferSize(cs);
    if (FAILED(ID3D12Device_CreateComputePipelineState(O.dev, &cd, &IID_ID3D12PipelineState, (void **)&DC.pso))) { logf_("3D depth: copy pipeline failed"); goto done; }
    {   /* v65: the widening copy; if this PC refuses it the plain copy is used and the rest of the new fill still works */
        ID3DBlob *cs2 = 0, *er2 = 0;
        if (FAILED(comp(g_cs_hlsl, sizeof g_cs_hlsl - 1, "vrprobe_depth", 0, 0, "CSD", "cs_5_0", 1u << 15, 0, &cs2, &er2)) || !cs2)
            logf_("edge fill: the widening depth copy did not compile (plain copy used): %s", er2 ? (const char *)ID3D10Blob_GetBufferPointer(er2) : "?");
        else { cd.CS.pShaderBytecode = ID3D10Blob_GetBufferPointer(cs2); cd.CS.BytecodeLength = ID3D10Blob_GetBufferSize(cs2);
            if (FAILED(ID3D12Device_CreateComputePipelineState(O.dev, &cd, &IID_ID3D12PipelineState, (void **)&DC.pso2))) { DC.pso2 = 0; logf_("edge fill: the widening depth copy's pipeline failed (plain copy used)"); }
            else logf_("edge fill: widening depth copy ready"); }
        if (cs2) ID3D10Blob_Release(cs2);
        if (er2) ID3D10Blob_Release(er2); }
    D3D12_DESCRIPTOR_HEAP_DESC hd; memset(&hd, 0, sizeof hd); hd.Type = D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV; hd.NumDescriptors = 2 + DSLOTS; hd.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE;
    if (FAILED(ID3D12Device_CreateDescriptorHeap(O.dev, &hd, &IID_ID3D12DescriptorHeap, (void **)&DC.heap))) { logf_("3D depth: heap failed"); goto done; }
    DC.inc = ID3D12Device_GetDescriptorHandleIncrementSize(O.dev, D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV);
    if (FAILED(ID3D12Device_CreateFence(O.dev, 0, D3D12_FENCE_FLAG_NONE, &IID_ID3D12Fence, (void **)&DC.fence))) { logf_("3D depth: fence failed"); goto done; }
    ok = 1; DC.ready = 1;
done:
    if (cs) ID3D10Blob_Release(cs); if (er) ID3D10Blob_Release(er); if (rsb) ID3D10Blob_Release(rsb);
    return ok;
}
static int dc_make_slots(UINT w, UINT h) {   /* first depth copy: four R32F textures any queue can use (simultaneous access) */
    D3D12_HEAP_PROPERTIES hp; memset(&hp, 0, sizeof hp); hp.Type = D3D12_HEAP_TYPE_DEFAULT;
    D3D12_RESOURCE_DESC rd; memset(&rd, 0, sizeof rd);
    rd.Dimension = D3D12_RESOURCE_DIMENSION_TEXTURE2D; rd.Width = w; rd.Height = h; rd.DepthOrArraySize = 1; rd.MipLevels = 1;
    rd.Format = DXGI_FORMAT_R32_FLOAT; rd.SampleDesc.Count = 1; rd.Flags = D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS | D3D12_RESOURCE_FLAG_ALLOW_SIMULTANEOUS_ACCESS;
    D3D12_CPU_DESCRIPTOR_HANDLE hu = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(DC.heap), hs = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(O.srvh);
    for (int i = 0; i < DSLOTS; i++) {
        HRESULT hr = ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &rd, D3D12_RESOURCE_STATE_COMMON, 0, &IID_ID3D12Resource, (void **)&DC.slot[i]);
        if (FAILED(hr)) { logf_("3D depth: depth texture %ux%u failed 0x%lx", w, h, hr); return 0; }
        D3D12_UNORDERED_ACCESS_VIEW_DESC uv; memset(&uv, 0, sizeof uv); uv.Format = DXGI_FORMAT_R32_FLOAT; uv.ViewDimension = D3D12_UAV_DIMENSION_TEXTURE2D;
        D3D12_CPU_DESCRIPTOR_HANDLE x = hu; x.ptr += (SIZE_T)(2 + i) * DC.inc; ID3D12Device_CreateUnorderedAccessView(O.dev, DC.slot[i], 0, &uv, x);
        D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = DXGI_FORMAT_R32_FLOAT; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
        sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
        D3D12_CPU_DESCRIPTOR_HANDLE y = hs; y.ptr += (SIZE_T)(3 + i) * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, DC.slot[i], &sv, y);
    }
    DC.w = w; DC.h = h; DC.made = 1; return 1;
}
static int mr_dispatch(ID3D12GraphicsCommandList *cl, const void *pr, int sl);   /* v67 */
/* NGX hook, the game's upscaler thread: copy this frame's depth into a free slot, recorded into DLSS's command list */
static void depth_capture(ID3D12GraphicsCommandList *cl, const void *pr) {
    if (!DC.ready || DC.failed || !cl) return;
    ID3D12Resource *res = (ID3D12Resource *)g_depth_res;
    if (!res) { InterlockedIncrement64(&DC.nores); return; }
    AcquireSRWLockExclusive(&DC.lk);
    { uint64_t t = GetTickCount64();   /* v52: depth textures of an earlier size, let go 5 s after the last list that could use them */
      for (int i = 0; i < 32; i++) if (DC.old[i] && t - DC.oldms[i] > 5000) { ID3D12Resource_Release(DC.old[i]); DC.old[i] = 0; } }
    if (!DC.devok) { ID3D12Device *dv = 0;
        if (FAILED(ID3D12GraphicsCommandList_GetDevice(cl, &IID_ID3D12Device, (void **)&dv)) || dv != O.dev || ID3D12GraphicsCommandList_GetType(cl) == D3D12_COMMAND_LIST_TYPE_COPY) {
            logf_("3D depth: DLSS's command list is on another device or a copy list (type %d): 3D off", (int)ID3D12GraphicsCommandList_GetType(cl)); DC.failed = 1; }
        else { DC.devok = 1; logf_("3D depth: DLSS's command list %p (type %d) is on the game's device: copying depth there", cl, (int)ID3D12GraphicsCommandList_GetType(cl)); }
        if (dv) ID3D12Device_Release(dv);
        if (DC.failed) { ReleaseSRWLockExclusive(&DC.lk); return; } }
    if ((void *)res != DC.srcres) {
        D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(res);
        DXGI_FORMAT vf = rd.Format == DXGI_FORMAT_R32G8X24_TYPELESS ? DXGI_FORMAT_R32_FLOAT_X8X24_TYPELESS :
                         rd.Format == DXGI_FORMAT_R32_TYPELESS || rd.Format == DXGI_FORMAT_R32_FLOAT ? DXGI_FORMAT_R32_FLOAT :
                         rd.Format == DXGI_FORMAT_R24G8_TYPELESS ? DXGI_FORMAT_R24_UNORM_X8_TYPELESS : DXGI_FORMAT_UNKNOWN;
        if (vf == DXGI_FORMAT_UNKNOWN || rd.Dimension != D3D12_RESOURCE_DIMENSION_TEXTURE2D || rd.Width < 64 || rd.Height < 64) {
            logf_("3D depth: the game's depth is %llux%u format %d: not readable here, 3D off", (unsigned long long)rd.Width, rd.Height, (int)rd.Format); DC.failed = 1; ReleaseSRWLockExclusive(&DC.lk); return; }
        if (!DC.made && !dc_make_slots((UINT)rd.Width, rd.Height)) { DC.failed = 1; ReleaseSRWLockExclusive(&DC.lk); return; }
        if ((UINT)rd.Width != DC.w || rd.Height != DC.h) {
            /* v52 (the tester, run 50: changing the upscaler mode in LarpCity's menu changes the game's render size; v35 gave up there
               ("3D off until the game restarts") and the headset went on drawing 3D from the last depth copy, frozen: broken
               depth). Now the copies are made again at the new size: first nothing may still be using the old ones (the
               headset's list run, the game's lists with a copy in them run or 0.5 s old), then they are set aside and let go
               5 s later. Pictures in between are shown without 3D */
            uint64_t t = GetTickCount64();
            if (!DC.resizing) { DC.resizing = 1; DC.resizems = t; DC.latest = -1;
                for (int i = 0; i < DSLOTS; i++) { DC.sig[i] = 0; DC.gen[i] = ++DC.gennext; }
                logf_("3D depth: the game's depth changed size from %ux%u to %llux%u: making the depth copies again", DC.w, DC.h, (unsigned long long)rd.Width, rd.Height); }
            UINT64 vd = O.vfence ? ID3D12Fence_GetCompletedValue(O.vfence) : 0; int busy = DC.vrusing >= 0;
            for (int i = 0; i < DSLOTS; i++) { if (DC.rd[i] && vd < DC.rd[i]) busy = 1; if (DC.pend[i] && t - DC.pendms[i] < 500) busy = 1; }
            if (busy && t - DC.resizems < 3000) { ReleaseSRWLockExclusive(&DC.lk); return; }
            for (int i = 0; i < DSLOTS; i++) { if (DC.pend[i]) { DC.pend[i] = 0; InterlockedDecrement(&DC.npend); } DC.rd[i] = 0;
                if (DC.slot[i]) { int q = 0; while (q < 32 && DC.old[q]) q++;
                    if (q < 32) { DC.old[q] = DC.slot[i]; DC.oldms[q] = t; }   /* no room: kept for good (never let go while it could be in use) */
                    DC.slot[i] = 0; } }
            if (!dc_make_slots((UINT)rd.Width, rd.Height)) { DC.failed = 1; ReleaseSRWLockExclusive(&DC.lk); return; }
            DC.resizing = 0; DC.resizes++;
            logf_("3D depth: depth copies made again at %ux%u after %llu ms%s", DC.w, DC.h, (unsigned long long)(t - DC.resizems), busy ? " (the old ones were still marked in use after 3 s)" : ""); }
        DC.srvi ^= 1;
        D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = vf; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
        sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1; sv.Texture2D.PlaneSlice = 0;
        D3D12_CPU_DESCRIPTOR_HANDLE x = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(DC.heap); x.ptr += (SIZE_T)DC.srvi * DC.inc;
        ID3D12Device_CreateShaderResourceView(O.dev, res, &sv, x);
        DC.srcres = res;
        logf_("3D depth: copying the game's depth %llux%u (format %d, read as %d) before every DLSS call", (unsigned long long)rd.Width, rd.Height, (int)rd.Format, (int)vf);
    }
    uint64_t now = GetTickCount64(); UINT64 vdone = O.vfence ? ID3D12Fence_GetCompletedValue(O.vfence) : 0;
    int b1 = DC.vrusing, b2 = -1; { int l = O.latest; if (l >= 0 && l < 3) b2 = O.srcds[l]; }
    int sl = -1;
    for (int t = 1; t <= DSLOTS && sl < 0; t++) { int c = (DC.latest + t + DSLOTS) % DSLOTS;
        if (c == b1 || c == b2) continue;
        if (DC.rd[c] && vdone < DC.rd[c]) continue;
        if (DC.pend[c]) { if (now - DC.pendms[c] < 500) continue; DC.pend[c] = 0; InterlockedDecrement(&DC.npend); DC.lost++; }
        sl = c; }
    if (sl < 0) { DC.skipped++; ReleaseSRWLockExclusive(&DC.lk); return; }
    D3D12_GPU_DESCRIPTOR_HANDLE g0 = ID3D12DescriptorHeap_GetGPUDescriptorHandleForHeapStart(DC.heap), g1 = g0;
    g0.ptr += (UINT64)DC.srvi * DC.inc; g1.ptr += (UINT64)(2 + sl) * DC.inc;
    int wide = g_fill && DC.pso2;   /* v65 */
    int mir = wide && g_mir && mr_dispatch(cl, pr, sl);   /* v67: the widening copy with car mirror glass set far; 0 = not possible in this call */
    if (!mir) {
    ID3D12GraphicsCommandList_SetDescriptorHeaps(cl, 1, &DC.heap);
    ID3D12GraphicsCommandList_SetComputeRootSignature(cl, DC.rs);
    ID3D12GraphicsCommandList_SetPipelineState(cl, wide ? DC.pso2 : DC.pso);
    ID3D12GraphicsCommandList_SetComputeRootDescriptorTable(cl, 0, g0);
    ID3D12GraphicsCommandList_SetComputeRootDescriptorTable(cl, 1, g1);
    ID3D12GraphicsCommandList_Dispatch(cl, (DC.w + 7) / 8, (DC.h + 7) / 8, 1); }
    DC.pend[sl] = cl; DC.pendms[sl] = now; InterlockedIncrement(&DC.npend); DC.sig[sl] = 0; DC.rd[sl] = 0; DC.gen[sl] = ++DC.gennext;
    DC.nearp[sl] = g_ffx_near; DC.farp[sl] = g_ffx_far; DC.latest = sl; DC.capms[sl] = now; DC.caps++;
    DC.jx[sl] = g_ffx_jit[0]; DC.jy[sl] = g_ffx_jit[1]; if (wide) DC.wides++;
    ReleaseSRWLockExclusive(&DC.lk);
}
/* ---- v39: UI layer probe (read-only study for "HUD in view") ----
   The PS5 mod's notes say the game draws all its UI (HUD, prompts, weapon wheel, menus) into its own 3840x2160 RGBA8
   layer and blends that over the picture. This looks for that layer among the PC textures the game uses as render
   targets: the command list's ResourceBarrier and Draw calls are watched (every texture that becomes a render target,
   how often, and how many draws go out while it is one), and textures of the back buffer's size with four 8-bit
   channels (not the back buffers themselves) are copied now and then, right after they stop being a render target, on
   the game's own command list, into a readback buffer: coverage of their alpha is logged and a small copy of each
   changed one is written to vrprobe-ui.bin. Nothing the game draws is changed. The probe ends by itself after 12 min
   (hooks taken out again). */
#define UIP_MAXRES 512
#define UIP_MAXCAND 12
#define UIP_SW 480
#define UIP_SH 270
typedef struct { UINT aacc, async; uint64_t lastforced; ID3D12Resource *res; UINT w, h; int fmt, flags, mips, samples, dim; volatile LONG64 enters, leaves, draws, post, enh; volatile LONG after, owner; int cand, issc; LONG64 l_enters, l_draws, l_post; volatile LONG scn, low; } uip_res_t;   /* v62 scn / low: snapshots that looked like a game picture / like a sparse UI layer */
typedef struct { void *volatile key; volatile LONG nrt; volatile LONG rt[4]; } uip_list_t;
typedef void (STDMETHODCALLTYPE *uip_draw_t)(ID3D12GraphicsCommandList *, UINT, UINT, UINT, UINT);
typedef void (STDMETHODCALLTYPE *uip_drawi_t)(ID3D12GraphicsCommandList *, UINT, UINT, UINT, INT, UINT);
typedef void (STDMETHODCALLTYPE *uip_rb_t)(ID3D12GraphicsCommandList *, UINT, const D3D12_RESOURCE_BARRIER *);
typedef void (STDMETHODCALLTYPE *uip_eb_t)(ID3D12GraphicsCommandList *, UINT32, const void *);
typedef struct { UINT32 SyncBefore, SyncAfter, AccessBefore, AccessAfter, LayoutBefore, LayoutAfter; ID3D12Resource *pResource; UINT32 Sub[6]; UINT32 Flags; } uip_texbar_t;   /* D3D12_TEXTURE_BARRIER */
typedef struct { UINT32 Type; UINT32 NumBarriers; const void *p; } uip_bgroup_t;                                                                                         /* D3D12_BARRIER_GROUP */
_Static_assert(sizeof(uip_texbar_t) == 64 && sizeof(uip_bgroup_t) == 16 && offsetof(uip_texbar_t, pResource) == 24, "enhanced barrier layout");
_Static_assert(offsetof(ID3D12GraphicsCommandListVtbl, ExecuteIndirect) / sizeof(void *) == 59, "command list vtable");
_Static_assert(offsetof(ID3D12GraphicsCommandListVtbl, OMSetRenderTargets) / sizeof(void *) == 46, "OMSetRenderTargets slot");
#define UIP_MAXVT 64
typedef void (STDMETHODCALLTYPE *uip_om_t)(ID3D12GraphicsCommandList *, UINT, const D3D12_CPU_DESCRIPTOR_HANDLE *, BOOL, const D3D12_CPU_DESCRIPTOR_HANDLE *);
#define UIP_SOM ((int)(offsetof(ID3D12GraphicsCommandListVtbl, OMSetRenderTargets) / sizeof(void *)))
typedef struct { void **vt; uip_draw_t draw; uip_drawi_t drawi; uip_rb_t rb; uip_om_t om; int type; volatile LONG64 lists, rbcalls, draws, rtenter, omcalls, omrts; LONG64 l_lists, l_rb, l_draws, l_rt, l_om, l_omrts; } uip_vt_t;
static uip_vt_t g_uvt[UIP_MAXVT]; static volatile LONG g_nuvt; static volatile LONG64 g_uvt_full, g_ecl_lists, g_ecl_calls, g_ecl_skiptype; static LONG64 g_l_ecl_lists, g_l_ecl_calls;
static SRWLOCK g_uvt_lk = SRWLOCK_INIT;
static uip_vt_t *uip_vte(void *cl) {   /* the table entry of this list's vtable (entry 0 if it is not known: should not happen) */
    (void)cl; return &g_uvt[0];   /* v42: one entry: the functions themselves are hooked, its pointers are the trampolines */
}
static struct {
    volatile LONG state;    /* 0 not installed, 3 installing, 1 active, 2 finished (hooks out), -1 failed */
    void **vt; void *fn[7]; void *volatile ei; volatile LONG64 ebtex; uip_draw_t draw; uip_drawi_t drawi; uip_rb_t rb; uip_eb_t eb; int sdraw, sdrawi, srb;
    SRWLOCK lk; uip_res_t res[UIP_MAXRES]; volatile LONG nres; uip_list_t lists[4096];
    volatile LONG ncand; int candres[UIP_MAXCAND]; uint64_t candlast[UIP_MAXCAND]; int candsaved[UIP_MAXCAND], candsnaps[UIP_MAXCAND]; float candtile[UIP_MAXCAND][32]; int candbox[UIP_MAXCAND][4];
    ID3D12Fence *fence; UINT64 fnext; ID3D12Resource *buf[2]; UINT64 bufsize;
    volatile LONG bstate[2]; void *blist[2]; int bcand[2]; UINT64 bfv[2]; uint64_t bms[2]; UINT bw[2], bh[2], bpitch[2]; int bfmt[2]; UINT bafter[2]; UINT64 boff[2];
    volatile LONG npend; volatile LONG64 rbcalls, ebcalls, listsfull, resfull, snaps, saved, lost, skipbusy;
    uint64_t t0, lastrep; LONG64 l_rb, l_eb, l_ffx; void *volatile scbuf[8]; volatile LONG nsc; volatile LONG post; HANDLE file; int totalsaved;
} UIP = { .lk = SRWLOCK_INIT };
static __thread int t_uip;
static uint8_t g_uip_px[UIP_SW * UIP_SH * 4];
static uip_list_t *uip_list(void *cl, int create) {
    uint32_t h = (uint32_t)(((uintptr_t)cl >> 4) * 0x9E3779B1u) >> 20;
    for (int t = 0; t < 16; t++) { uip_list_t *L = &UIP.lists[(h + t) & 4095]; void *k = L->key;
        if (k == cl) return L;
        if (!k) { if (!create) return 0; if (InterlockedCompareExchangePointer((void *volatile *)&L->key, cl, 0) == 0 || L->key == cl) return L; } }
    if (create) UIP.listsfull++;
    return 0;
}
static int uip_fmt8(int f) { return (f >= 27 && f <= 32) || (f >= 87 && f <= 93); }   /* R8G8B8A8 / B8G8R8A8/X8 families */
static int uip_res(ID3D12Resource *r, int create) {
    LONG n = UIP.nres;
    for (LONG i = 0; i < n; i++) if (UIP.res[i].res == r) return (int)i;
    if (!create) return -1;
    if (n >= UIP_MAXRES) { UIP.resfull++; return -1; }   /* full: no lock taken on the game's threads */
    AcquireSRWLockExclusive(&UIP.lk);
    n = UIP.nres; int at = -1;
    for (LONG i = 0; i < n; i++) if (UIP.res[i].res == r) { at = (int)i; break; }
    if (at < 0 && n < UIP_MAXRES) {
        uip_res_t *e = &UIP.res[n]; memset(e, 0, sizeof *e);
        D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(r);
        e->res = r; e->w = (UINT)rd.Width; e->h = rd.Height; e->fmt = (int)rd.Format; e->flags = (int)rd.Flags; e->mips = rd.MipLevels; e->samples = (int)rd.SampleDesc.Count; e->dim = (int)rd.Dimension; e->cand = -1;
        for (LONG k = 0; k < UIP.nsc && k < 8; k++) if (UIP.scbuf[k] == (void *)r) e->issc = 1;
        UINT bw = O.bw ? O.bw : 3840, bh = O.bh ? O.bh : 2160;
        if (!e->issc && rd.Dimension == D3D12_RESOURCE_DIMENSION_TEXTURE2D && ((e->w == bw && e->h == bh) || (e->w == 3840 && e->h == 2160)) && uip_fmt8(e->fmt) && e->samples == 1 && rd.DepthOrArraySize == 1 && UIP.ncand < UIP_MAXCAND) {
            e->cand = UIP.ncand; UIP.candres[e->cand] = (int)n; UIP.ncand++;
            logf_("UI probe: candidate %d: texture %p %ux%u format %d (flags 0x%x, %d mip levels): picture-sized, 4x8 bits, used as a render target", e->cand, r, e->w, e->h, e->fmt, e->flags, e->mips); }
        at = (int)n; MemoryBarrier(); UIP.nres = n + 1;
    } else if (at < 0) UIP.resfull++;
    ReleaseSRWLockExclusive(&UIP.lk);
    return at;
}
static void uip_enter(void *cl, ID3D12Resource *r, int enh) {
    int i = uip_res(r, 1); if (i < 0) return;
    uip_res_t *e = &UIP.res[i]; e->enters++; if (UIP.post) e->post++; if (enh) e->enh++;
    uip_list_t *L = uip_list(cl, 1); if (!L) return;
    LONG n = L->nrt; if (n < 0 || n > 4) n = 0;
    for (LONG k = 0; k < n; k++) if (L->rt[k] == i) { e->owner = (LONG)(L - UIP.lists) + 1; return; }
    if (n < 4) { L->rt[n] = i; L->nrt = n + 1; }
    e->owner = (LONG)(L - UIP.lists) + 1;
}
static int uip_leave(ID3D12Resource *r, UINT after) {
    int i = uip_res(r, 0); if (i < 0) return -1;
    uip_res_t *e = &UIP.res[i]; e->leaves++; e->after = (LONG)after;
    LONG ow = e->owner; e->owner = 0;
    if (ow > 0 && ow <= 4096) { uip_list_t *L = &UIP.lists[ow - 1]; LONG n = L->nrt; if (n > 4) n = 4;
        for (LONG k = 0; k < n; k++) if (L->rt[k] == i) { L->rt[k] = L->rt[n - 1]; L->nrt = n - 1; break; } }
    return i;
}
static void uip_snapshot(ID3D12GraphicsCommandList *cl, int ri, UINT after, UINT sub, const uip_texbar_t *eb) {
    uip_res_t *e = &UIP.res[ri]; int c = e->cand; if (c < 0 || c >= UIP_MAXCAND || e->issc) return;
    uint64_t now = GetTickCount64();
    if (!UIP.fence || !UIP.buf[0] || !UIP.buf[1] || now - UIP.candlast[c] < 4000 || UIP.candsaved[c] >= 40 || UIP.totalsaved >= 220) return;
    if (!eb && sub != D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES && sub != 0) return;
    if (eb) {   /* v43: enhanced barriers: one mip only, the barrier covers mip 0, no split barrier, a known layout after */
        if (e->mips != 1 || eb->LayoutAfter == 0xffffffffu || ((eb->SyncBefore | eb->SyncAfter) & 0x80000000u) || !UIP.eb) return;
        if (eb->Sub[1] == 0) { if (eb->Sub[0] != 0xffffffffu && eb->Sub[0] != 0) return; }
        else if (eb->Sub[0] != 0 || eb->Sub[2] != 0 || eb->Sub[4] != 0) return; }
    for (LONG k = 0; k < UIP.nsc && k < 8; k++) if (UIP.scbuf[k] == (void *)e->res) { e->issc = 1; return; }
    if (!TryAcquireSRWLockExclusive(&UIP.lk)) return;
    int bi = -1; for (int k = 0; k < 2; k++) if (UIP.bstate[k] == 0) { bi = k; break; }
    if (bi < 0) { UIP.skipbusy++; ReleaseSRWLockExclusive(&UIP.lk); return; }
    D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(e->res);
    D3D12_PLACED_SUBRESOURCE_FOOTPRINT fp; UINT rows = 0; UINT64 rowsz = 0, total = 0; memset(&fp, 0, sizeof fp);
    ID3D12Device_GetCopyableFootprints(O.dev, &rd, 0, 1, 0, &fp, &rows, &rowsz, &total);
    UIP.candlast[c] = now;
    if (!total || total > UIP.bufsize || rd.SampleDesc.Count != 1 || fp.Footprint.Width < 64 || fp.Footprint.Height < 64) { ReleaseSRWLockExclusive(&UIP.lk); return; }
    t_uip = 1;
    D3D12_RESOURCE_BARRIER x; memset(&x, 0, sizeof x); x.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; x.Transition.pResource = e->res; x.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    x.Transition.StateBefore = (D3D12_RESOURCE_STATES)after; x.Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_SOURCE;
    int need = !eb && !(after & D3D12_RESOURCE_STATE_COPY_SOURCE);
    uip_vt_t *ve = uip_vte(cl);
    uip_texbar_t y; uip_bgroup_t yg; memset(&y, 0, sizeof y);
    if (eb) {   /* the layout the game left it in -> readable by a copy (the layout itself stays when it already allows that) */
        UINT la = eb->LayoutAfter; int keep = la == 0 || la == 1 || la == 7 || la == 18 || la == 19 || la == 22;
        y.SyncBefore = eb->SyncAfter; y.SyncAfter = 0x200; y.AccessBefore = eb->AccessAfter; y.AccessAfter = 0x800; y.LayoutBefore = la; y.LayoutAfter = keep ? la : 7;
        y.pResource = e->res; y.Sub[0] = 0xffffffffu; yg.Type = 1; yg.NumBarriers = 1; yg.p = &y;
        UIP.eb(cl, 1, &yg); }
    if (need) ve->rb(cl, 1, &x);
    D3D12_TEXTURE_COPY_LOCATION d, s; memset(&d, 0, sizeof d); memset(&s, 0, sizeof s);
    d.pResource = UIP.buf[bi]; d.Type = D3D12_TEXTURE_COPY_TYPE_PLACED_FOOTPRINT; d.PlacedFootprint = fp;
    s.pResource = e->res; s.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX; s.SubresourceIndex = 0;
    ID3D12GraphicsCommandList_CopyTextureRegion(cl, &d, 0, 0, 0, &s, 0);
    if (need) { x.Transition.StateBefore = D3D12_RESOURCE_STATE_COPY_SOURCE; x.Transition.StateAfter = (D3D12_RESOURCE_STATES)after; ve->rb(cl, 1, &x); }
    if (eb) { UINT t1 = y.SyncBefore, t2 = y.AccessBefore, t3 = y.LayoutBefore; y.SyncBefore = y.SyncAfter; y.AccessBefore = y.AccessAfter; y.LayoutBefore = y.LayoutAfter; y.SyncAfter = t1; y.AccessAfter = t2; y.LayoutAfter = t3;
        UIP.eb(cl, 1, &yg); }
    t_uip = 0;
    UIP.blist[bi] = cl; UIP.bcand[bi] = c; UIP.bms[bi] = now; UIP.bw[bi] = fp.Footprint.Width; UIP.bh[bi] = fp.Footprint.Height; UIP.bpitch[bi] = fp.Footprint.RowPitch; UIP.boff[bi] = fp.Offset;
    UIP.bfmt[bi] = (int)rd.Format; UIP.bafter[bi] = after; UIP.bfv[bi] = 0; MemoryBarrier(); UIP.bstate[bi] = 1; InterlockedIncrement(&UIP.npend); UIP.snaps++;
    ReleaseSRWLockExclusive(&UIP.lk);
}
static int uip_ours(void *cl) { return cl == (void *)O.vcl || cl == (void *)O.pcl; }
/* ---- v44: the HUD layer ----
   Run 43 found the game's UI layer: a picture-sized RGBA8 texture, drawn once a frame after the upscale, then put over
   the picture (premultiplied alpha). Every frame, right after the game's barrier takes it out of render-target use, a
   copy is recorded on the game's own list into one of four textures of ours (simultaneous access, like the depth
   copies); the ExecuteCommandLists hook signals our fence after that list. The present takes the newest copy that has
   been run; the VR thread makes the scene without the HUD from it, and draws the HUD flat on top (see vr_thread). */
#define USLOTS 4
static struct {
    volatile LONG made, failed, locks; ID3D12Resource *volatile res; uint64_t lastseen, rejms;
    ID3D12Resource *slot[USLOTS]; ID3D12Fence *fence; UINT64 fnext;
    SRWLOCK lk; volatile LONG npend;
    void *pend[USLOTS]; uint64_t pendms[USLOTS], capms[USLOTS]; UINT64 sig[USLOTS], rd[USLOTS]; LONG64 gen[USLOTS], gennext; int latest, vrusing;
    volatile LONG64 caps, skipped, sigs, lost, notready, none, drawn, odd, stale, reused; void *rej[16]; volatile LONG nrej;
    /* v62: Vodka's taller picture modes: the game hands the display a scene plane and a UI plane, and Vodka lays the UI plane over the scene at the present */
    ID3D12Resource *volatile plane[8]; volatile LONG nplane, planeadd; void *prej[16]; volatile LONG nprej; uint64_t prejms; int byplane;
    volatile LONG64 plsrv, plcaps, plveto, plbad;
} UL = { .lk = SRWLOCK_INIT, .latest = -1, .vrusing = -1 };
static int ul_make_slots(void) {   /* under UL.lk */
    D3D12_HEAP_PROPERTIES hp; memset(&hp, 0, sizeof hp); hp.Type = D3D12_HEAP_TYPE_DEFAULT;
    D3D12_RESOURCE_DESC rd; memset(&rd, 0, sizeof rd);
    rd.Dimension = D3D12_RESOURCE_DIMENSION_TEXTURE2D; rd.Width = O.bw; rd.Height = O.bh; rd.DepthOrArraySize = 1; rd.MipLevels = 1;
    rd.Format = O.fmt; rd.SampleDesc.Count = 1; rd.Flags = D3D12_RESOURCE_FLAG_ALLOW_RENDER_TARGET | D3D12_RESOURCE_FLAG_ALLOW_SIMULTANEOUS_ACCESS;
    D3D12_CPU_DESCRIPTOR_HANDLE hs = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(O.srvh);
    for (int i = 0; i < USLOTS; i++) {
        HRESULT hr = ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &rd, D3D12_RESOURCE_STATE_COMMON, 0, &IID_ID3D12Resource, (void **)&UL.slot[i]);
        if (FAILED(hr) || !UL.slot[i]) { logf_("HUD layer: copy texture %ux%u format %d failed 0x%lx", O.bw, O.bh, (int)O.fmt, hr); return 0; }
        D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = O.fmt; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
        sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
        D3D12_CPU_DESCRIPTOR_HANDLE y = hs; y.ptr += (SIZE_T)(9 + i) * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, UL.slot[i], &sv, y);
    }
    return 1;
}
static void ul_capture(ID3D12GraphicsCommandList *cl, const uip_texbar_t *eb) {   /* the game's thread: its barrier just took this texture out of render-target use */
    ID3D12Resource *r = eb->pResource; UINT la = eb->LayoutAfter;
    if (UL.failed || !UIP.eb || !r) return;
    uint64_t now = GetTickCount64();
    if (r != UL.res) {   /* which texture is the UI layer: picture-sized, the picture's format, read by a shader after it is drawn */
        if (!(eb->AccessAfter & 0x80u) || (eb->AccessAfter & 0x80000000u) || !(la == 1 || la == 6 || la == 19 || la == 21)) return;
        if (UL.res && now - UL.lastseen < 3000) return;
        if (now - UL.rejms > 10000) { memset(UL.rej, 0, sizeof UL.rej); UL.rejms = now; }
        for (int i = 0; i < 16; i++) if (UL.rej[i] == (void *)r) return;
        D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(r);
        int fit = rd.Dimension == D3D12_RESOURCE_DIMENSION_TEXTURE2D && (UINT)rd.Width == O.bw && rd.Height == O.bh && rd.Format == O.fmt &&
                  (rd.Format == DXGI_FORMAT_R8G8B8A8_UNORM || rd.Format == DXGI_FORMAT_B8G8R8A8_UNORM) && rd.MipLevels == 1 && rd.SampleDesc.Count == 1 && rd.DepthOrArraySize == 1;
        for (LONG k = 0; k < UIP.nsc && k < 8; k++) if (UIP.scbuf[k] == (void *)r) fit = 0;
        if (!fit) { UL.rej[(UL.nrej++) & 15] = (void *)r; return; }
        AcquireSRWLockExclusive(&UL.lk);
        if (!UL.made) {
            if (!ul_make_slots()) { UL.failed = 1; ReleaseSRWLockExclusive(&UL.lk); logf_("HUD layer: no copies: the HUD stays in the game picture"); return; }
            UL.made = 1; }
        UL.res = r; UL.byplane = 0; UL.lastseen = now; LONG nl = ++UL.locks;
        ReleaseSRWLockExclusive(&UL.lk);
        if (nl <= 6) logf_("HUD layer: the game's UI layer is texture %p (%ux%u format %d, flags 0x%x; after it is drawn: layout %u, access 0x%x, sync 0x%x): copied every frame from now",
                           r, (UINT)rd.Width, rd.Height, (int)rd.Format, (int)rd.Flags, la, eb->AccessAfter, eb->SyncAfter);
    }
    /* one mip, the barrier covers mip 0, no split barrier, a known layout after (the same rules as the run 43 snapshots) */
    if (((eb->SyncBefore | eb->SyncAfter) & 0x80000000u) || la == 0xffffffffu) { UL.odd++; return; }
    if (eb->Sub[1] == 0) { if (eb->Sub[0] != 0xffffffffu && eb->Sub[0] != 0) { UL.odd++; return; } }
    else if (eb->Sub[0] != 0 || eb->Sub[2] != 0 || eb->Sub[4] != 0) { UL.odd++; return; }
    UL.lastseen = now;
    UINT64 vdone = O.vfence ? ID3D12Fence_GetCompletedValue(O.vfence) : 0;
    AcquireSRWLockExclusive(&UL.lk);
    int b1 = UL.vrusing, b2 = -1; { int l = O.latest; if (l >= 0 && l < 3) b2 = O.srcui[l]; }
    int sl = -1;
    for (int t = 1; t < USLOTS && sl < 0; t++) { int c = (UL.latest + t + USLOTS) % USLOTS;   /* never the newest copy: the next present takes it */
        if (c == b1 || c == b2) continue;
        if (UL.rd[c] && vdone < UL.rd[c]) continue;
        if (UL.pend[c]) { if (now - UL.pendms[c] < 500) continue; UL.pend[c] = 0; InterlockedDecrement(&UL.npend); UL.lost++; }
        sl = c; }
    if (sl < 0) { UL.skipped++; ReleaseSRWLockExclusive(&UL.lk); return; }
    t_uip = 1;
    uip_texbar_t y; uip_bgroup_t yg; memset(&y, 0, sizeof y);
    int keep = la == 0 || la == 1 || la == 7 || la == 18 || la == 19 || la == 22;   /* layouts a copy can read from as they are */
    y.SyncBefore = eb->SyncAfter; y.SyncAfter = 0x200; y.AccessBefore = eb->AccessAfter; y.AccessAfter = 0x800; y.LayoutBefore = la; y.LayoutAfter = keep ? la : 7;
    y.pResource = r; y.Sub[0] = 0xffffffffu; yg.Type = 1; yg.NumBarriers = 1; yg.p = &y;
    UIP.eb(cl, 1, &yg);
    D3D12_TEXTURE_COPY_LOCATION d, s; memset(&d, 0, sizeof d); memset(&s, 0, sizeof s);
    d.pResource = UL.slot[sl]; d.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX; d.SubresourceIndex = 0;
    s.pResource = r; s.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX; s.SubresourceIndex = 0;
    ID3D12GraphicsCommandList_CopyTextureRegion(cl, &d, 0, 0, 0, &s, 0);
    { UINT t1 = y.SyncBefore, t2 = y.AccessBefore, t3 = y.LayoutBefore; y.SyncBefore = y.SyncAfter; y.AccessBefore = y.AccessAfter; y.LayoutBefore = y.LayoutAfter; y.SyncAfter = t1; y.AccessAfter = t2; y.LayoutAfter = t3; }
    UIP.eb(cl, 1, &yg);
    t_uip = 0;
    UL.pend[sl] = cl; UL.pendms[sl] = now; UL.capms[sl] = now; InterlockedIncrement(&UL.npend); UL.sig[sl] = 0; UL.rd[sl] = 0; UL.gen[sl] = ++UL.gennext;
    UL.latest = sl; UL.caps++;
    ReleaseSRWLockExclusive(&UL.lk);
}
/* ---- v62: the UI plane in Vodka's taller picture modes ----
   There the game does not lay its UI over its picture itself: it presents two planes (run 58: each picture-sized, each leaving
   render-target use to the plain "common" layout), and Vodka's present copies the scene plane into the window's back buffer and
   draws the UI plane over it (planes.rs: CreateShaderResourceView of the plane, then a 3-vertex draw, blend ONE / 1 - alpha).
   So: every picture-sized texture that leaves render-target use to "common" is noted as a plane; when a view of a noted plane
   is created and the next draw on that thread is a 3-vertex draw, that list is Vodka's present laying this plane over the
   scene: the plane is copied right there, on that list, into one of the HUD layer's copies (the exact UI of that present). */
static __thread ID3D12Resource *t_plsrv;
_Static_assert(offsetof(ID3D12DeviceVtbl, CreateShaderResourceView) / sizeof(void *) == 18, "device vtable");
typedef void (STDMETHODCALLTYPE *csrv_t)(ID3D12Device *, ID3D12Resource *, const D3D12_SHADER_RESOURCE_VIEW_DESC *, D3D12_CPU_DESCRIPTOR_HANDLE);
static void *volatile g_csrv; static volatile LONG g_csrv_state;   /* 0 not tried, 1 hooked, -1 not hooked */
static void STDMETHODCALLTYPE hk_csrv(ID3D12Device *dv, ID3D12Resource *r, const D3D12_SHADER_RESOURCE_VIEW_DESC *v, D3D12_CPU_DESCRIPTOR_HANDLE h) {
    ((csrv_t)g_csrv)(dv, r, v, h);
    LONG n = UL.nplane; if (!n || !r || !v) return;
    if (n > 8) n = 8;
    for (LONG i = 0; i < n; i++) if (UL.plane[i] == r) { if (v->ViewDimension == D3D12_SRV_DIMENSION_TEXTURE2D) { t_plsrv = r; UL.plsrv++; } return; }
}
static int ul_fit(ID3D12Resource *r, D3D12_RESOURCE_DESC *out) {
    D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(r);
    int fit = rd.Dimension == D3D12_RESOURCE_DIMENSION_TEXTURE2D && (UINT)rd.Width == O.bw && rd.Height == O.bh && rd.Format == O.fmt &&
              (rd.Format == DXGI_FORMAT_R8G8B8A8_UNORM || rd.Format == DXGI_FORMAT_B8G8R8A8_UNORM) && rd.MipLevels == 1 && rd.SampleDesc.Count == 1 && rd.DepthOrArraySize == 1;
    for (LONG k = 0; k < UIP.nsc && k < 8; k++) if (UIP.scbuf[k] == (void *)r) fit = 0;
    if (out) *out = rd;
    return fit;
}
static void ul_plane_note(ID3D12Resource *r) {   /* the game's threads: this texture just left render-target use to the "common" layout */
    LONG n = UL.nplane; if (n > 8) n = 8;
    for (LONG i = 0; i < n; i++) if (UL.plane[i] == r) return;
    uint64_t now = GetTickCount64();
    if (now - UL.prejms > 10000) { memset(UL.prej, 0, sizeof UL.prej); UL.prejms = now; }
    for (int i = 0; i < 16; i++) if (UL.prej[i] == (void *)r) return;
    D3D12_RESOURCE_DESC rd;
    if (!ul_fit(r, &rd)) { UL.prej[(UL.nprej++) & 15] = (void *)r; return; }
    AcquireSRWLockExclusive(&UL.lk);
    n = UL.nplane; if (n > 8) n = 8; int have = 0;
    for (LONG i = 0; i < n; i++) if (UL.plane[i] == r) have = 1;
    LONG na = 0;
    if (!have) { if (n < 8) { UL.plane[n] = r; MemoryBarrier(); UL.nplane = n + 1; } else UL.plane[(UL.planeadd) & 7] = r;   /* full: the oldest entry goes (planes made again at another size) */
        na = ++UL.planeadd; }
    ReleaseSRWLockExclusive(&UL.lk);
    if (!have && na <= 16) logf_("HUD layer: texture %p (%ux%u format %d) left render-target use to the plain layout: noted as a display plane (%ld so far)", r, (UINT)rd.Width, rd.Height, (int)rd.Format, (long)na);
}
static void ul_capture_plane(ID3D12GraphicsCommandList *cl, ID3D12Resource *r) {   /* Vodka's present thread, on its present list, right before it draws this plane over the scene */
    if (UL.failed || !O.hudok || !g_hud || !r) return;
    uint64_t now = GetTickCount64();
    if (UL.res && !UL.byplane && now - UL.lastseen < 3000) return;   /* the one-plane way (the game lays its UI over the picture itself) is live */
    { int ri = uip_res(r, 0); if (ri >= 0 && UIP.res[ri].scn >= 3 && UIP.res[ri].scn > UIP.res[ri].low) { UL.plveto++; return; } }   /* it has looked like a game picture, not like a UI layer */
    D3D12_RESOURCE_DESC rd;
    if (!ul_fit(r, &rd)) { UL.plbad++; return; }
    UINT64 vdone = O.vfence ? ID3D12Fence_GetCompletedValue(O.vfence) : 0;
    AcquireSRWLockExclusive(&UL.lk);
    if (!UL.made) {
        if (!ul_make_slots()) { UL.failed = 1; ReleaseSRWLockExclusive(&UL.lk); logf_("HUD layer: no copies: the HUD stays in the game picture"); return; }
        UL.made = 1; }
    if (UL.res != r || !UL.byplane) { UL.res = r; UL.byplane = 1; LONG nl = ++UL.locks;
        if (nl <= 8) logf_("HUD layer: the UI plane of this present is texture %p (%ux%u format %d): Vodka lays it over the scene; copied at every present from now", r, (UINT)rd.Width, rd.Height, (int)rd.Format); }
    UL.lastseen = now;
    int b1 = UL.vrusing, b2 = -1; { int l = O.latest; if (l >= 0 && l < 3) b2 = O.srcui[l]; }
    int sl = -1;
    for (int t = 1; t < USLOTS && sl < 0; t++) { int c = (UL.latest + t + USLOTS) % USLOTS;
        if (c == b1 || c == b2) continue;
        if (UL.rd[c] && vdone < UL.rd[c]) continue;
        if (UL.pend[c]) { if (now - UL.pendms[c] < 500) continue; UL.pend[c] = 0; InterlockedDecrement(&UL.npend); UL.lost++; }
        sl = c; }
    if (sl < 0) { UL.skipped++; ReleaseSRWLockExclusive(&UL.lk); return; }
    /* the plane is in the "common" layout with no access held: a copy may read it as it is (Vodka's own shader reads it the same way) */
    t_uip = 1;
    D3D12_TEXTURE_COPY_LOCATION d, s; memset(&d, 0, sizeof d); memset(&s, 0, sizeof s);
    d.pResource = UL.slot[sl]; d.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX; d.SubresourceIndex = 0;
    s.pResource = r; s.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX; s.SubresourceIndex = 0;
    ID3D12GraphicsCommandList_CopyTextureRegion(cl, &d, 0, 0, 0, &s, 0);
    t_uip = 0;
    UL.pend[sl] = cl; UL.pendms[sl] = now; UL.capms[sl] = now; InterlockedIncrement(&UL.npend); UL.sig[sl] = 0; UL.rd[sl] = 0; UL.gen[sl] = ++UL.gennext;
    UL.latest = sl; UL.caps++; UL.plcaps++;
    ReleaseSRWLockExclusive(&UL.lk);
}
static void uip_count(void *cl) {
    if (UIP.state != 1 || uip_ours(cl)) return;
    uip_list_t *L = uip_list(cl, 0); if (!L) return;
    LONG n = L->nrt; if (n > 4) n = 4;
    for (LONG k = 0; k < n; k++) { LONG i = L->rt[k]; if (i >= 0 && i < UIP_MAXRES) UIP.res[i].draws++; }
}
static void STDMETHODCALLTYPE hk_uip_draw(ID3D12GraphicsCommandList *cl, UINT a, UINT b, UINT c, UINT d) { uip_vt_t *v = uip_vte(cl); { ID3D12Resource *pr = t_plsrv; if (pr) { t_plsrv = 0; if (a == 3 && b == 1 && !t_uip && !uip_ours(cl)) ul_capture_plane(cl, pr); } }   /* v62 */ if (UIP.state == 1 && !uip_ours(cl)) { v->draws++; uip_count(cl); } v->draw(cl, a, b, c, d); }
static void STDMETHODCALLTYPE hk_uip_drawi(ID3D12GraphicsCommandList *cl, UINT a, UINT b, UINT c, INT d, UINT e) { uip_vt_t *v = uip_vte(cl); t_plsrv = 0; if (UIP.state == 1 && !uip_ours(cl)) { v->draws++; uip_count(cl); } v->drawi(cl, a, b, c, d, e); }
static void STDMETHODCALLTYPE hk_uip_rb(ID3D12GraphicsCommandList *cl, UINT n, const D3D12_RESOURCE_BARRIER *b) {
    uip_vt_t *v = uip_vte(cl);
    v->rb(cl, n, b);
    if (UIP.state != 1 || !b || t_uip || uip_ours(cl)) return;
    UIP.rbcalls++; v->rbcalls++;
    for (UINT i = 0; i < n && i < 64; i++) {
        if (b[i].Type != D3D12_RESOURCE_BARRIER_TYPE_TRANSITION || (b[i].Flags & D3D12_RESOURCE_BARRIER_FLAG_BEGIN_ONLY)) continue;
        ID3D12Resource *r = b[i].Transition.pResource; if (!r) continue;
        UINT sb = (UINT)b[i].Transition.StateBefore, sa = (UINT)b[i].Transition.StateAfter;
        if (sa & D3D12_RESOURCE_STATE_RENDER_TARGET) { v->rtenter++; uip_enter(cl, r, 0); }
        else if (sb & D3D12_RESOURCE_STATE_RENDER_TARGET) { int ri = uip_leave(r, sa);
            if (ri >= 0 && UIP.res[ri].cand >= 0 && b[i].Flags == D3D12_RESOURCE_BARRIER_FLAG_NONE) uip_snapshot(cl, ri, sa, b[i].Transition.Subresource, 0); }
    }
}
static void STDMETHODCALLTYPE hk_uip_eb(ID3D12GraphicsCommandList *cl, UINT32 n, const void *groups) {   /* v43: enhanced barriers (ID3D12GraphicsCommandList7::Barrier, slot 80): followed, and candidates copied */
    UIP.eb(cl, n, groups);
    LONG st = UIP.state;
    if ((st != 1 && st != 2) || !groups || uip_ours(cl)) return;
    if (st == 1) UIP.ebcalls++;
    const uip_bgroup_t *g = (const uip_bgroup_t *)groups;
    for (UINT32 i = 0; i < n && i < 16; i++) { if (g[i].Type != 1 || !g[i].p) continue;
        const uip_texbar_t *t = (const uip_texbar_t *)g[i].p;
        for (UINT32 k = 0; k < g[i].NumBarriers && k < 64; k++) { ID3D12Resource *r = t[k].pResource; if (!r) continue;
            if (st == 1) { UIP.ebtex++;
            if (t[k].LayoutAfter == 2 && t[k].LayoutBefore != 2) { g_uvt[0].rtenter++; uip_enter(cl, r, 1); }
            else if (t[k].LayoutBefore == 2 && t[k].LayoutAfter != 2) { int ri = uip_leave(r, 0x80000000u | (t[k].LayoutAfter & 0xffffu));
                if (ri >= 0) { UIP.res[ri].aacc = t[k].AccessAfter; UIP.res[ri].async = t[k].SyncAfter;
                    if (UIP.res[ri].cand >= 0) uip_snapshot(cl, ri, 0x80000000u | (t[k].LayoutAfter & 0xffffu), 0, &t[k]); } } }
            if (t[k].LayoutBefore == 2 && t[k].LayoutAfter != 2 && O.hudok && g_hud) ul_capture(cl, &t[k]);   /* v44 */
            if (t[k].LayoutBefore == 2 && t[k].LayoutAfter == 0 && O.hudok && g_csrv_state == 1) ul_plane_note(r);   /* v62 */
        } }
}
typedef void (STDMETHODCALLTYPE *uip_ei_t)(ID3D12GraphicsCommandList *, ID3D12CommandSignature *, UINT, ID3D12Resource *, UINT64, ID3D12Resource *, UINT64);
volatile LONG64 g_uip_cnt[3];
static void STDMETHODCALLTYPE hk_uip_ei(ID3D12GraphicsCommandList *cl, ID3D12CommandSignature *sg, UINT mx, ID3D12Resource *ab, UINT64 ao, ID3D12Resource *cb, UINT64 co) {   /* v43: LarpCity draws through ExecuteIndirect */
    if (UIP.state == 1 && !uip_ours(cl)) { g_uip_cnt[0]++; uip_count(cl); }
    ((uip_ei_t)UIP.ei)(cl, sg, mx, ab, ao, cb, co);
}
static void STDMETHODCALLTYPE hk_uip_om(ID3D12GraphicsCommandList *cl, UINT n, const D3D12_CPU_DESCRIPTOR_HANDLE *rt, BOOL one, const D3D12_CPU_DESCRIPTOR_HANDLE *ds) {
    uip_vt_t *v = uip_vte(cl); if (UIP.state == 1 && !uip_ours(cl)) { v->omcalls++; v->omrts += n; } v->om(cl, n, rt, one, ds); }
/* v42: runs 40/41 showed the game's lists do not call through the vtables we patched (10,000 draws a frame by
   LarpCity's count, none seen). So the D3D12 functions themselves are hooked (a 5-byte jump at their start, the moved
   instructions run from a trampoline). Only starts made of plain register/stack instructions are taken; anything else
   is logged and left alone. ExecuteIndirect, BeginRenderPass and the enhanced Barrier call are only counted, through a
   stub that changes no register. The hooks stay in as pass-throughs when the probe ends. */
void *volatile g_uip_ctr[3];   /* counted only: ExecuteIndirect (59), BeginRenderPass (68), Barrier (80) */
extern char uip_cnt0[], uip_cnt1[], uip_cnt2[];
__asm__(".text\n.globl uip_cnt0\nuip_cnt0:\n  lock incq g_uip_cnt(%rip)\n  jmp *g_uip_ctr(%rip)\n"
        ".globl uip_cnt1\nuip_cnt1:\n  lock incq g_uip_cnt+8(%rip)\n  jmp *g_uip_ctr+8(%rip)\n"
        ".globl uip_cnt2\nuip_cnt2:\n  lock incq g_uip_cnt+16(%rip)\n  jmp *g_uip_ctr+16(%rip)\n");
static LONG64 g_l_uip_cnt[3];
static int uip_ilen(const uint8_t *p) {   /* length of one movable prologue instruction, 0 = not one we take */
    int i = 0; uint8_t rex = 0;
    if ((p[0] & 0xf0) == 0x40) { rex = p[0]; i = 1; }
    uint8_t op = p[i];
    if (op == 0x90 && !rex) return 1;
    if (op >= 0x50 && op <= 0x57) return i + 1;                                   /* push reg */
    if (op >= 0xb8 && op <= 0xbf) return i + ((rex & 8) ? 9 : 5);                 /* mov reg, imm */
    if (op == 0x89 || op == 0x8b || op == 0x8d || op == 0x33 || op == 0x31 || op == 0x85 || op == 0x3b || op == 0x39 || op == 0x2b || op == 0x03 || op == 0x63) {
        uint8_t m = p[i + 1], mod = m >> 6, rm = m & 7; int n = i + 2;
        if (mod == 3) return op == 0x8d ? 0 : n;
        if (mod == 0 && rm == 5) return 0;                                        /* rip-relative: cannot be moved */
        if (rm == 4) { uint8_t sib = p[n]; n++; if (mod == 0 && (sib & 7) == 5) n += 4; }
        if (mod == 1) n += 1; else if (mod == 2) n += 4;
        return n;
    }
    if (op == 0x83 && (p[i + 1] >> 6) == 3) return i + 3;                         /* add/sub/and/cmp reg, imm8 */
    if (op == 0x81 && (p[i + 1] >> 6) == 3) return i + 6;                         /* the same with imm32 */
    return 0;
}
static uint8_t *g_hookpage; static int g_hookused;
static void *install_jmp_hook(const char *name, uint8_t *fn, const uint8_t *want, int keep, void *hook, void *volatile *tramp_out);
static uint8_t *g_d3dpage; static int g_d3dused;
static int uip_detour(const char *name, uint8_t *fn, void *hook, void *volatile *tramp_out) {
    char w[160]; where(w, sizeof w, (uintptr_t)fn);
    if (!fn || !is_exec(fn) || !readable(fn, 32)) { logf_("UI probe: %s at %s: not code, left alone", name, w); return 0; }
    int keep = 0; while (keep < 5) { int l = uip_ilen(fn + keep); if (!l) break; keep += l; }
    char hex[32 * 3 + 1]; for (int k = 0; k < 32; k++) sprintf(hex + k * 3, "%02x ", fn[k]);
    if (keep < 5 || keep > 16 || ((uintptr_t)fn & 15)) { logf_("UI probe: %s at %s NOT hooked (start not plain enough, %d bytes read): %s", name, w, keep, hex); return 0; }
    uint8_t *sp = g_hookpage; int su = g_hookused; g_hookpage = g_d3dpage; g_hookused = g_d3dused;
    void *r = install_jmp_hook(name, fn, fn, keep, hook, tramp_out);
    g_d3dpage = g_hookpage; g_d3dused = g_hookused; g_hookpage = sp; g_hookused = su;
    logf_("UI probe: %s at %s %s (%d bytes moved): %s", name, w, r ? "hooked" : "NOT hooked", keep, hex);
    return r != 0;
}
static void uip_install(ID3D12GraphicsCommandList *cl) {   /* the game's thread, first DLSS call: note the functions; the key thread hooks them */
    if (InterlockedCompareExchange(&UIP.state, 3, 0) != 0) return;
    void **vt = *(void ***)cl;
    if (!readable(vt, 60 * sizeof(void *))) { logf_("UI probe: command list vtable not readable: not installed"); UIP.state = -1; return; }
    UIP.fn[0] = vt[12]; UIP.fn[1] = vt[13]; UIP.fn[2] = vt[26]; UIP.fn[3] = vt[UIP_SOM]; UIP.fn[4] = vt[59];
    if (readable(vt, 81 * sizeof(void *))) { UIP.fn[5] = vt[68]; UIP.fn[6] = vt[80]; }
    UIP.vt = vt;
    {   char path[MAX_PATH]; strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-ui.bin");
        UIP.file = CreateFileA(path, GENERIC_WRITE, FILE_SHARE_READ, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, 0); if (UIP.file == INVALID_HANDLE_VALUE) UIP.file = 0; }
    MemoryBarrier(); UIP.state = 4;
}
static void STDMETHODCALLTYPE hk_uip_rb(ID3D12GraphicsCommandList *cl, UINT n, const D3D12_RESOURCE_BARRIER *b);
static void uip_hook_fns(void) {   /* key thread */
    uip_vt_t *e = &g_uvt[0]; memset(e, 0, sizeof *e); e->vt = UIP.vt; g_nuvt = 1;
    char a[160]; where(a, sizeof a, (uintptr_t)UIP.vt);
    logf_("UI probe: the DLSS list's vtable is %s; hooking the D3D12 functions behind it", a);
    int ok = 0;
    ok += uip_detour("ResourceBarrier", (uint8_t *)UIP.fn[2], (void *)hk_uip_rb, (void *volatile *)&e->rb);
    ok += uip_detour("OMSetRenderTargets", (uint8_t *)UIP.fn[3], (void *)hk_uip_om, (void *volatile *)&e->om);
    ok += uip_detour("DrawInstanced", (uint8_t *)UIP.fn[0], (void *)hk_uip_draw, (void *volatile *)&e->draw);
    ok += uip_detour("DrawIndexedInstanced", (uint8_t *)UIP.fn[1], (void *)hk_uip_drawi, (void *volatile *)&e->drawi);
    uip_detour("ExecuteIndirect", (uint8_t *)UIP.fn[4], (void *)hk_uip_ei, &UIP.ei);
    if (UIP.fn[5]) uip_detour("slot 68, BeginRenderPass (counted only)", (uint8_t *)UIP.fn[5], (void *)uip_cnt1, &g_uip_ctr[1]);
    if (UIP.fn[6]) uip_detour("Barrier (enhanced, slot 80)", (uint8_t *)UIP.fn[6], (void *)hk_uip_eb, (void *volatile *)&UIP.eb);
    UIP.t0 = GetTickCount64(); UIP.lastrep = UIP.t0; UIP.l_ffx = g_ffx_calls; MemoryBarrier(); UIP.state = 1;
    logf_("UI probe: watching for 12 min (%d of 4 main functions hooked; snapshots to vrprobe-ui.bin %s)", ok, UIP.file ? "ready" : "NOT writable");
}
static void uip_setup(void) {   /* present thread, at headset output setup: our fence and two readback buffers */
    if (UIP.fence || !O.dev || !O.bw || !O.bh) return;
    ID3D12Fence *f = 0; if (FAILED(ID3D12Device_CreateFence(O.dev, 0, D3D12_FENCE_FLAG_NONE, &IID_ID3D12Fence, (void **)&f)) || !f) { logf_("UI probe: no fence: no snapshots"); return; }
    UINT64 size = (UINT64)((O.bw * 4 + 255) & ~255u) * O.bh; if (size < 3840ull * 4 * 2160) size = 3840ull * 4 * 2160;
    D3D12_HEAP_PROPERTIES hp; memset(&hp, 0, sizeof hp); hp.Type = D3D12_HEAP_TYPE_READBACK;
    D3D12_RESOURCE_DESC rd; memset(&rd, 0, sizeof rd); rd.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER; rd.Width = size; rd.Height = 1; rd.DepthOrArraySize = 1; rd.MipLevels = 1; rd.SampleDesc.Count = 1; rd.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
    for (int i = 0; i < 2; i++) { ID3D12Resource *r = 0;
        if (FAILED(ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &rd, D3D12_RESOURCE_STATE_COPY_DEST, 0, &IID_ID3D12Resource, (void **)&r)) || !r) { logf_("UI probe: no readback buffer: no snapshots"); return; }
        UIP.buf[i] = r; }
    UIP.bufsize = size; MemoryBarrier(); UIP.fence = f;
}
static void uip_note_sc(void *bb) {   /* present thread: the swapchain's own buffers are not candidates */
    LONG n = UIP.nsc; for (LONG k = 0; k < n && k < 8; k++) if (UIP.scbuf[k] == bb) return;
    if (n < 8) { UIP.scbuf[n] = bb; UIP.nsc = n + 1; }
    LONG nr = UIP.nres; for (LONG i = 0; i < nr; i++) if ((void *)UIP.res[i].res == bb) UIP.res[i].issc = 1;
}
static const char *uip_state_name(UINT s, char *tmp) {
    if (s & 0x80000000u) { UINT l = s & 0xffffu;
        return l == 0 ? "common/present" : l == 1 ? "generic read" : l == 3 ? "unordered access" : l == 6 ? "shader resource" : l == 7 ? "copy source" : l == 8 ? "copy dest" : l == 9 ? "resolve source" : l == 18 ? "direct-queue common" :
               l == 19 ? "direct-queue generic read" : l == 21 ? "direct-queue shader resource" : l == 22 ? "direct-queue copy source" : (sprintf(tmp, "layout %u", l), tmp); }
    return s == 0 ? "common/present" : s == 0x80 ? "pixel shader resource" : s == 0x40 ? "non-pixel shader resource" : s == 0xc0 ? "shader resource" : s == 0x800 ? "copy source" : s == 0x400 ? "copy dest" : s == 0x8 ? "unordered access" : (sprintf(tmp, "0x%x", s), tmp);
}
static void uip_process(int bi) {   /* key thread: a finished copy: alpha coverage, and a small copy to the file when it changed */
    int c = UIP.bcand[bi]; UINT bw = UIP.bw[bi], bh = UIP.bh[bi], pitch = UIP.bpitch[bi];
    uint8_t *p = 0; D3D12_RANGE rr = { (SIZE_T)UIP.boff[bi], (SIZE_T)(UIP.boff[bi] + (UINT64)pitch * bh) };
    if (FAILED(ID3D12Resource_Map(UIP.buf[bi], 0, &rr, (void **)&p)) || !p) { UIP.lost++; return; }
    p += UIP.boff[bi];
    LONG64 cov = 0, asum = 0, opaque = 0; int box[4] = { UIP_SW, UIP_SH, -1, -1 }; float tile[32]; int tn[32]; memset(tile, 0, sizeof tile); memset(tn, 0, sizeof tn);
    LONG64 lum = 0;
    for (int y = 0; y < UIP_SH; y++) { const uint8_t *row = p + (SIZE_T)(((UINT64)(2 * y + 1) * bh) / (2 * UIP_SH)) * pitch;
        for (int x = 0; x < UIP_SW; x++) { const uint8_t *s = row + (SIZE_T)(((UINT64)(2 * x + 1) * bw) / (2 * UIP_SW)) * 4; uint8_t *o = &g_uip_px[(y * UIP_SW + x) * 4];
            o[0] = s[0]; o[1] = s[1]; o[2] = s[2]; o[3] = s[3]; asum += s[3]; lum += s[0] + s[1] + s[2];
            if (s[3] > 12) { cov++; if (x < box[0]) box[0] = x; if (y < box[1]) box[1] = y; if (x > box[2]) box[2] = x; if (y > box[3]) box[3] = y; }
            if (s[3] > 250) opaque++;
            int t = (y * 4 / UIP_SH) * 8 + (x * 8 / UIP_SW); tile[t] += s[3] / 255.f; tn[t]++; } }
    D3D12_RANGE wr = { 0, 0 }; ID3D12Resource_Unmap(UIP.buf[bi], 0, &wr);
    int n = UIP_SW * UIP_SH, changed = UIP.candsaved[c] == 0;
    for (int t = 0; t < 32; t++) { tile[t] = tn[t] ? tile[t] / (float)tn[t] : 0.f; if (fabsf(tile[t] - UIP.candtile[c][t]) > 0.02f) changed = 1; }
    for (int k = 0; k < 4; k++) if (abs(box[k] - UIP.candbox[c][k]) >= 6) changed = 1;
    UIP.candsnaps[c]++;
    {   /* v62: the look of a game picture (alpha in a per-pixel pattern over about half of it, hardly any of it fully opaque) or of a sparse UI layer */
        uip_res_t *re = &UIP.res[UIP.candres[c]]; double cv = (double)cov / n, op = (double)opaque / n, av = (double)asum / 255.0 / n;
        if (cv > 0.35 && cv < 0.75 && op < 0.05 && av > 0.15 && av < 0.40) re->scn++; else if (cv < 0.20 && av < 0.10) re->low++; }
    int savedas = -1;
    { uip_res_t *re = &UIP.res[UIP.candres[c]]; if (UIP.bms[bi] - re->lastforced > 30000) { changed = 1; re->lastforced = UIP.bms[bi]; } }   /* v43: every candidate at least every 30 s */
    if (changed && UIP.file && UIP.candsaved[c] < 40 && UIP.totalsaved < 220) {
        uint32_t h[16]; memset(h, 0, sizeof h); h[0] = 0x31534955u; h[1] = (uint32_t)c; h[2] = (uint32_t)UIP.candsaved[c]; h[3] = bw; h[4] = bh; h[5] = (uint32_t)UIP.bfmt[bi]; h[6] = UIP_SW; h[7] = UIP_SH; h[8] = UIP.bafter[bi]; h[9] = (uint32_t)(cov * 1000 / n);
        uint64_t ms = UIP.bms[bi] - UIP.t0; memcpy(&h[10], &ms, 8); uint64_t rp = (uint64_t)(uintptr_t)UIP.res[UIP.candres[c]].res; memcpy(&h[12], &rp, 8);
        DWORD wr1 = 0, wr2 = 0; WriteFile(UIP.file, h, sizeof h, &wr1, 0); WriteFile(UIP.file, g_uip_px, sizeof g_uip_px, &wr2, 0);
        if (wr1 == sizeof h && wr2 == sizeof g_uip_px) { savedas = UIP.candsaved[c]++; UIP.totalsaved++; UIP.saved++; memcpy(UIP.candtile[c], tile, sizeof tile); memcpy(UIP.candbox[c], box, sizeof box); } }
    char tmp[32];
    if (savedas >= 0 || UIP.candsnaps[c] % 12 == 1)
        logf_("UI probe: candidate %d at %.0f s (stopped being a render target, then: %s): alpha covers %.1f%% of it (fully opaque %.1f%%), box x %d-%d y %d-%d of %dx%d, average alpha %.3f, average colour %.3f%s",
              c, (double)(UIP.bms[bi] - UIP.t0) / 1000.0, uip_state_name(UIP.bafter[bi], tmp), 100.0 * (double)cov / n, 100.0 * (double)opaque / n, box[0], box[2], box[1], box[3], UIP_SW, UIP_SH,
              (double)asum / 255.0 / n, (double)lum / 765.0 / n, savedas >= 0 ? "" : " (same as the last saved: not saved)");
    if (savedas >= 0) logf_("UI probe: saved as snapshot %d of candidate %d", savedas, c);
}
static void uip_finish(void) {
    if (UIP.file) { CloseHandle(UIP.file); UIP.file = 0; }
    logf_("UI probe: finished (12 min): the hooks stay in as pass-throughs; %lld snapshots taken, %lld saved, %lld lost, %lld skipped (buffers busy)", UIP.snaps, UIP.saved, UIP.lost, UIP.skipbusy);
}
static void uip_report(int final) {
    uint64_t now = GetTickCount64(); LONG64 fx = g_ffx_calls, rb = UIP.rbcalls, eb = UIP.ebcalls; LONG nr = UIP.nres; int lines = 0; char tmp[32];
    logf_("UI probe last %.0f s: %lld game frames, %lld ResourceBarrier calls, %lld enhanced Barrier calls; %ld render-target textures seen so far, %ld candidates; tables full %lld/%lld",
          (double)(now - UIP.lastrep) / 1000.0, fx - UIP.l_ffx, rb - UIP.l_rb, eb - UIP.l_eb, nr, UIP.ncand, UIP.listsfull, UIP.resfull);
    LONG64 frames = fx - UIP.l_ffx; if (frames < 1) frames = 1;
    { LONG64 el = g_ecl_lists, ec = g_ecl_calls; uip_vt_t *e = &g_uvt[0]; LONG64 c = e->draws, d = e->rtenter, o = e->omcalls, orr = e->omrts, x0 = g_uip_cnt[0], x1 = g_uip_cnt[1], x2 = g_uip_cnt[2];
      logf_("UI probe:   a frame: %.1f ExecuteCommandLists calls with %.1f lists; %.0f draws, %.1f ResourceBarrier calls (%.2f into render target), %.1f OMSetRenderTargets calls (%.1f targets), %.1f ExecuteIndirect, %.1f slot-68 (BeginRenderPass), %.1f enhanced Barrier calls",
            (double)(ec - g_l_ecl_calls) / (double)frames, (double)(el - g_l_ecl_lists) / (double)frames, (double)(c - e->l_draws) / (double)frames, (double)(rb - UIP.l_rb) / (double)frames, (double)(d - e->l_rt) / (double)frames,
            (double)(o - e->l_om) / (double)frames, (double)(orr - e->l_omrts) / (double)frames, (double)(x0 - g_l_uip_cnt[0]) / (double)frames, (double)(x1 - g_l_uip_cnt[1]) / (double)frames, (double)(eb - UIP.l_eb) / (double)frames);
      g_l_ecl_lists = el; g_l_ecl_calls = ec; e->l_draws = c; e->l_rt = d; e->l_om = o; e->l_omrts = orr; g_l_uip_cnt[0] = x0; g_l_uip_cnt[1] = x1; g_l_uip_cnt[2] = x2; }
    for (int pass = 0; pass < 2; pass++)
    for (LONG i = 0; i < nr && lines < (pass ? 60 : 200); i++) { uip_res_t *e = &UIP.res[i]; LONG64 en = e->enters, dr = e->draws, po = e->post;
        if ((e->cand >= 0) != (pass == 0)) continue;
        if (en == e->l_enters && dr == e->l_draws) continue;
        lines++;
        logf_("UI probe:   target %ld %p %ux%u format %d flags 0x%x mips %d samples %d%s%s%s: became a render target %.2f times a frame (%.2f after the upscale), %.1f draws a frame while one, then: %s (access 0x%x)",
              i, e->res, e->w, e->h, e->fmt, e->flags, e->mips, e->samples, e->cand >= 0 ? " [CANDIDATE]" : "", e->issc ? " [swapchain buffer]" : "", e->enh ? " [enhanced barriers]" : "",
              (double)(en - e->l_enters) / (double)frames, (double)(po - e->l_post) / (double)frames, (double)(dr - e->l_draws) / (double)frames, e->leaves ? uip_state_name((UINT)e->after, tmp) : "(never left)", e->aacc);
        e->l_enters = en; e->l_draws = dr; e->l_post = po; }
    UIP.lastrep = now; UIP.l_ffx = fx; UIP.l_rb = rb; UIP.l_eb = eb; (void)final;
}
static void uip_poll(void) {   /* key thread, every 10 ms */
    if (UIP.state == 4) uip_hook_fns();
    if (!g_csrv_state && O.dev && O.hudok && (UIP.state == 1 || UIP.state == 2) && g_uvt[0].draw) {   /* v62: once the draw hooks are in: the device's CreateShaderResourceView */
        void **dvt = *(void ***)O.dev; int slot = (int)(offsetof(ID3D12DeviceVtbl, CreateShaderResourceView) / sizeof(void *));
        int ok = readable(dvt, (slot + 1) * sizeof(void *)) && uip_detour("CreateShaderResourceView (for the UI plane of Vodka's taller picture modes)", (uint8_t *)dvt[slot], (void *)hk_csrv, &g_csrv);
        if (!ok && readable(dvt, (slot + 1) * sizeof(void *)) && dvt[slot] != (void *)hk_csrv) {   /* the function's start could not be moved: the device's table entry instead */
            DWORD o2; if (VirtualProtect(&dvt[slot], sizeof(void *), PAGE_READWRITE, &o2)) { g_csrv = dvt[slot]; MemoryBarrier(); InterlockedExchangePointer(&dvt[slot], (void *)hk_csrv); VirtualProtect(&dvt[slot], sizeof(void *), o2, &o2); ok = 1;
                logf_("HUD layer: CreateShaderResourceView taken through the device's function table instead"); } }
        MemoryBarrier(); g_csrv_state = ok ? 1 : -1;
        if (!ok) logf_("HUD layer: CreateShaderResourceView not hooked: in Vodka's taller picture modes the HUD stays in the game picture"); }
    if (UIP.state != 1) return;
    uint64_t now = GetTickCount64();
    for (int k = 0; k < 2; k++) {
        LONG st = UIP.bstate[k];
        if (st == 2 && UIP.fence && ID3D12Fence_GetCompletedValue(UIP.fence) >= UIP.bfv[k]) { uip_process(k); UIP.bstate[k] = 0; }
        else if (st == 1 && now - UIP.bms[k] > 3000) { AcquireSRWLockExclusive(&UIP.lk); if (UIP.bstate[k] == 1) { UIP.bstate[k] = 0; InterlockedDecrement(&UIP.npend); UIP.lost++; } ReleaseSRWLockExclusive(&UIP.lk); }
        else if (st == 2 && now - UIP.bms[k] > 10000) { UIP.bstate[k] = 0; UIP.lost++; } }
    if (now - UIP.lastrep >= 30000) uip_report(0);
    if (now - UIP.t0 > 12 * 60 * 1000 && UIP.bstate[0] == 0 && UIP.bstate[1] == 0) { uip_report(1); UIP.state = 2; uip_finish(); }
}
typedef int32_t (*ngx_eval_t)(ID3D12GraphicsCommandList *cl, const void *fh, const void *pr, void *cb);
static ngx_eval_t volatile g_ngx_orig; static uint8_t *g_ngx_fn; static volatile LONG g_ngx_state; static LONG64 g_ngx_ffx0;   /* state: 0 not yet, 1 pointer swapped, 2 code hook, -1 failed */
/* ---- v66: reflection probe (read-only study for "depth in ray-traced reflections") ----
   With ray reconstruction on, Vodka hands DLSS at every upscale: the game's reflection hit distance (how far the thing a
   pixel reflects is), normals with roughness, specular and diffuse albedo. All of them sit in the NGX parameter object our
   EvaluateFeature hook receives. On F12 (and a few times by itself) one frame's values are copied at half the render size
   into two textures of ours, read back, and written to vrprobe-refl-NN.bin beside the log. Nothing the game draws or the
   headset shows is changed. Texture A = hit distance, roughness, specular albedo (luma), the game's depth;
   texture B = the upscaler's input colour (rgb), diffuse albedo (luma). */
static const char g_rp_hlsl[] =
"Texture2D<float> D : register(t0); Texture2D<float> H : register(t1); Texture2D<float4> N : register(t2);\n"
"Texture2D<float4> S : register(t3); Texture2D<float4> A : register(t4); Texture2D<float4> C : register(t5);\n"
"RWTexture2D<float4> UA : register(u0); RWTexture2D<float4> UB : register(u1);\n"
"[numthreads(8, 8, 1)] void CS(uint3 i : SV_DispatchThreadID) {\n"
"  int3 p = int3(i.xy * 2, 0);\n"
"  float d = D.Load(p); float h = H.Load(p); float4 n = N.Load(p);\n"
"  float3 s = S.Load(p).rgb; float3 a = A.Load(p).rgb; float3 c = C.Load(p).rgb;\n"
"  float3 lw = float3(0.2126, 0.7152, 0.0722);\n"
"  UA[i.xy] = float4(h, n.w, dot(s, lw), d);\n"
"  UB[i.xy] = float4(c, dot(a, lw)); }\n";
#define RP_MAXKEY 24
#define RP_MAXAUTO 0   /* v67: none by itself */
#pragma pack(push, 1)
typedef struct {
    char magic[4]; uint32_t ver, w, h, pitch, srcw, srch, present;   /* present: bit 0 hit, 1 normals, 2 specular, 3 albedo, 4 colour, 5 roughness given apart */
    uint32_t fmt[6], dimw[6], dimh[6];                               /* depth, hit, normals, specular, albedo, colour: DXGI format and size of what the game side handed over */
    float nearp, farp, fov, jit[2]; int64_t frame; uint64_t tick; uint32_t trigger, index;   /* trigger: 1 key, 2 by itself */
    uint16_t st[8]; uint8_t pad[96];
} rp_head_t;
#pragma pack(pop)
static struct {
    int ready, failed, getidx; ID3D12RootSignature *rs; ID3D12PipelineState *pso; ID3D12DescriptorHeap *heap; UINT inc;
    ID3D12Resource *ta, *tb, *rb; UINT w, h, pitch; UINT64 off2; unsigned char *map;   /* off2: where texture B starts in the read-back buffer (a multiple of 512, as placed copies need) */
    volatile LONG state, want; void *volatile list; volatile uint64_t ms; int nkey, nauto, nfile; uint64_t lastauto, wantms;
    rp_head_t hd; volatile LONG64 nohit, lost, taken;
} RP;
typedef int32_t (*ngx_get_t)(const void *self, const char *name, void *out);
static int rp_readable(const void *p, SIZE_T n) {
    MEMORY_BASIC_INFORMATION mi; if (!p || !VirtualQuery(p, &mi, sizeof mi)) return 0;
    if (mi.State != MEM_COMMIT || (mi.Protect & (PAGE_NOACCESS | PAGE_GUARD)) || !(mi.Protect & (PAGE_READONLY | PAGE_READWRITE | PAGE_WRITECOPY | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE | PAGE_EXECUTE_WRITECOPY))) return 0;
    return (const uint8_t *)p + n <= (const uint8_t *)mi.BaseAddress + mi.RegionSize;
}
/* a pointer the parameter object gave: taken for a D3D12 resource only when it has the same function table as the game's depth */
static int rp_is_res(const void *p) {
    const void *dr = g_depth_res; if (!p || !dr || !rp_readable(p, 8) || !rp_readable(dr, 8)) return 0;
    return *(void *const *)p == *(void *const *)dr;
}
static ID3D12Resource *rp_get(const void *pr, int idx, const char *name) {
    if (!rp_readable(pr, 8)) return 0;
    void **vt = *(void ***)pr; if (!rp_readable(vt, 16 * sizeof(void *)) || !vt[idx]) return 0;
    void *out = 0; int32_t r = ((ngx_get_t)vt[idx])(pr, name, &out);
    return ((uint32_t)r & 0xFFF00000u) != 0xBAD00000u && rp_is_res(out) ? (ID3D12Resource *)out : 0;
}
static int rp_pipeline(void) {   /* present thread, at headset output setup */
    HMODULE dcm = LoadLibraryA("d3dcompiler_47.dll");
    typedef HRESULT (WINAPI *compile_t)(const void *, SIZE_T, const char *, const void *, void *, const char *, const char *, UINT, UINT, ID3DBlob **, ID3DBlob **);
    compile_t comp = dcm ? (compile_t)GetProcAddress(dcm, "D3DCompile") : 0;
    typedef HRESULT (WINAPI *ser_t)(const D3D12_ROOT_SIGNATURE_DESC *, D3D_ROOT_SIGNATURE_VERSION, ID3DBlob **, ID3DBlob **);
    HMODULE d3d = GetModuleHandleA("d3d12.dll"); ser_t ser = d3d ? (ser_t)GetProcAddress(d3d, "D3D12SerializeRootSignature") : 0;
    if (!comp || !ser || !O.dev) { logf_("reflection probe: no compiler: off"); return 0; }
    ID3DBlob *cs = 0, *er = 0, *rsb = 0; int ok = 0;
    if (FAILED(comp(g_rp_hlsl, sizeof g_rp_hlsl - 1, "vrprobe_refl", 0, 0, "CS", "cs_5_0", 1u << 15, 0, &cs, &er)) || !cs) {
        logf_("reflection probe: shader failed: %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); goto done; }
    D3D12_DESCRIPTOR_RANGE rg[2]; memset(rg, 0, sizeof rg);
    rg[0].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_SRV; rg[0].NumDescriptors = 6; rg[1].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_UAV; rg[1].NumDescriptors = 2;
    D3D12_ROOT_PARAMETER rp[2]; memset(rp, 0, sizeof rp);
    for (int i = 0; i < 2; i++) { rp[i].ParameterType = D3D12_ROOT_PARAMETER_TYPE_DESCRIPTOR_TABLE; rp[i].DescriptorTable.NumDescriptorRanges = 1; rp[i].DescriptorTable.pDescriptorRanges = &rg[i]; rp[i].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL; }
    D3D12_ROOT_SIGNATURE_DESC rsd; memset(&rsd, 0, sizeof rsd); rsd.NumParameters = 2; rsd.pParameters = rp;
    if (er) { ID3D10Blob_Release(er); er = 0; }
    if (FAILED(ser(&rsd, D3D_ROOT_SIGNATURE_VERSION_1, &rsb, &er)) || !rsb ||
        FAILED(ID3D12Device_CreateRootSignature(O.dev, 0, ID3D10Blob_GetBufferPointer(rsb), ID3D10Blob_GetBufferSize(rsb), &IID_ID3D12RootSignature, (void **)&RP.rs))) { logf_("reflection probe: root signature failed"); goto done; }
    D3D12_COMPUTE_PIPELINE_STATE_DESC cd; memset(&cd, 0, sizeof cd); cd.pRootSignature = RP.rs;
    cd.CS.pShaderBytecode = ID3D10Blob_GetBufferPointer(cs); cd.CS.BytecodeLength = ID3D10Blob_GetBufferSize(cs);
    if (FAILED(ID3D12Device_CreateComputePipelineState(O.dev, &cd, &IID_ID3D12PipelineState, (void **)&RP.pso))) { logf_("reflection probe: pipeline failed"); goto done; }
    D3D12_DESCRIPTOR_HEAP_DESC hd; memset(&hd, 0, sizeof hd); hd.Type = D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV; hd.NumDescriptors = 8; hd.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE;
    if (FAILED(ID3D12Device_CreateDescriptorHeap(O.dev, &hd, &IID_ID3D12DescriptorHeap, (void **)&RP.heap))) { logf_("reflection probe: heap failed"); goto done; }
    RP.inc = ID3D12Device_GetDescriptorHandleIncrementSize(O.dev, D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV);
    RP.lastauto = GetTickCount64(); ok = 1; MemoryBarrier(); RP.ready = 1;
    logf_("reflection probe: ready. Ctrl+F12 while you look at a reflection records one sample (up to %d), %d are taken by itself; files vrprobe-refl-NN.bin beside this log", RP_MAXKEY, RP_MAXAUTO);
done:
    if (cs) ID3D10Blob_Release(cs);
    if (er) ID3D10Blob_Release(er);
    if (rsb) ID3D10Blob_Release(rsb);
    return ok;
}
static int rp_make(UINT w, UINT h) {   /* the upscaler thread, at the first sample: two half-size textures and one read-back buffer */
    D3D12_HEAP_PROPERTIES hp; memset(&hp, 0, sizeof hp); hp.Type = D3D12_HEAP_TYPE_DEFAULT;
    D3D12_RESOURCE_DESC rd; memset(&rd, 0, sizeof rd);
    rd.Dimension = D3D12_RESOURCE_DIMENSION_TEXTURE2D; rd.Width = w; rd.Height = h; rd.DepthOrArraySize = 1; rd.MipLevels = 1;
    rd.Format = DXGI_FORMAT_R16G16B16A16_FLOAT; rd.SampleDesc.Count = 1; rd.Flags = D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS;
    if (FAILED(ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &rd, D3D12_RESOURCE_STATE_UNORDERED_ACCESS, 0, &IID_ID3D12Resource, (void **)&RP.ta)) || !RP.ta ||
        FAILED(ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &rd, D3D12_RESOURCE_STATE_UNORDERED_ACCESS, 0, &IID_ID3D12Resource, (void **)&RP.tb)) || !RP.tb) { logf_("reflection probe: textures %ux%u failed", w, h); return 0; }
    UINT pitch = (w * 8 + 255) & ~255u; UINT64 off2 = ((UINT64)pitch * h + 511) & ~511ull;
    D3D12_HEAP_PROPERTIES hr; memset(&hr, 0, sizeof hr); hr.Type = D3D12_HEAP_TYPE_READBACK;
    D3D12_RESOURCE_DESC bd; memset(&bd, 0, sizeof bd); bd.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER; bd.Width = off2 + (UINT64)pitch * h; bd.Height = 1; bd.DepthOrArraySize = 1; bd.MipLevels = 1; bd.SampleDesc.Count = 1; bd.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
    if (FAILED(ID3D12Device_CreateCommittedResource(O.dev, &hr, D3D12_HEAP_FLAG_NONE, &bd, D3D12_RESOURCE_STATE_COPY_DEST, 0, &IID_ID3D12Resource, (void **)&RP.rb)) || !RP.rb) { logf_("reflection probe: read-back buffer failed"); return 0; }
    void *m = 0; if (FAILED(ID3D12Resource_Map(RP.rb, 0, 0, &m)) || !m) { logf_("reflection probe: read-back buffer could not be mapped"); return 0; }
    D3D12_CPU_DESCRIPTOR_HANDLE h0 = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(RP.heap);
    D3D12_UNORDERED_ACCESS_VIEW_DESC uv; memset(&uv, 0, sizeof uv); uv.Format = DXGI_FORMAT_R16G16B16A16_FLOAT; uv.ViewDimension = D3D12_UAV_DIMENSION_TEXTURE2D;
    D3D12_CPU_DESCRIPTOR_HANDLE x = h0; x.ptr += (SIZE_T)6 * RP.inc; ID3D12Device_CreateUnorderedAccessView(O.dev, RP.ta, 0, &uv, x);
    x = h0; x.ptr += (SIZE_T)7 * RP.inc; ID3D12Device_CreateUnorderedAccessView(O.dev, RP.tb, 0, &uv, x);
    RP.map = (unsigned char *)m; RP.w = w; RP.h = h; RP.pitch = pitch; RP.off2 = off2;
    logf_("reflection probe: sample textures %ux%u made", w, h);
    return 1;
}
static DXGI_FORMAT rp_view_fmt(DXGI_FORMAT f, int depth) {
    if (depth) return f == DXGI_FORMAT_R32G8X24_TYPELESS ? DXGI_FORMAT_R32_FLOAT_X8X24_TYPELESS : f == DXGI_FORMAT_R32_TYPELESS || f == DXGI_FORMAT_R32_FLOAT ? DXGI_FORMAT_R32_FLOAT :
                      f == DXGI_FORMAT_R24G8_TYPELESS ? DXGI_FORMAT_R24_UNORM_X8_TYPELESS : DXGI_FORMAT_UNKNOWN;
    switch ((int)f) {
    case DXGI_FORMAT_R16_FLOAT: case DXGI_FORMAT_R32_FLOAT: case DXGI_FORMAT_R16G16B16A16_FLOAT: case DXGI_FORMAT_R32G32B32A32_FLOAT: case DXGI_FORMAT_R11G11B10_FLOAT:
    case DXGI_FORMAT_R8G8B8A8_UNORM: case DXGI_FORMAT_R10G10B10A2_UNORM: case DXGI_FORMAT_B8G8R8A8_UNORM: case DXGI_FORMAT_R16_UNORM: case DXGI_FORMAT_R8_UNORM: case DXGI_FORMAT_R16G16_FLOAT:
        return f;
    case DXGI_FORMAT_R16G16B16A16_TYPELESS: return DXGI_FORMAT_R16G16B16A16_FLOAT;
    case DXGI_FORMAT_R16_TYPELESS: return DXGI_FORMAT_R16_FLOAT;
    case DXGI_FORMAT_R32_TYPELESS: return DXGI_FORMAT_R32_FLOAT;
    case DXGI_FORMAT_R8G8B8A8_TYPELESS: return DXGI_FORMAT_R8G8B8A8_UNORM;
    case DXGI_FORMAT_R10G10B10A2_TYPELESS: return DXGI_FORMAT_R10G10B10A2_UNORM;
    default: return DXGI_FORMAT_UNKNOWN; }
}
/* ---- v67: car mirrors as windows ----
   Run 72's samples: a car mirror sits in the game's depth as its flat glass (rear-view 0.39 m, side 0.5-0.7 m), so in 3D
   its picture is painted on the glass. No reflected distance exists in what the game side hands DLSS (the "hit
   distance" there is the surface's own distance). What does exist: roughness (normals' w), specular and diffuse albedo.
   A texel is taken for mirror glass when it is smooth (roughness under 0.08), strongly reflecting (specular over 0.5),
   has almost no colour of its own (albedo under 0.05), and lies within 8 depth texels of a place whose surroundings
   8 texels each way are the same and flat (so thin chrome strips and curved shiny things are left alone). Such a texel
   gets the depth of a point MR_DIST metres behind the glass: the eye pass then treats the mirror as a window, its frame
   moves between the eyes and the picture stays behind it. The copy also widens near things by one texel as v65's did
   (the glass's own texels no longer count as near). Near things in a mirror (the driver's face) sit far too: the price.
   If the upscaler's call carries no such textures (ray reconstruction off) the copy is made as in v65. */
#define MR_SETS 16
#define MR_DIST 10.f
static const char g_mr_hlsl[] =
"Texture2D<float> D : register(t0); Texture2D<float4> N : register(t1); Texture2D<float4> S : register(t2); Texture2D<float4> A : register(t3);\n"
"RWTexture2D<float> U : register(u0);\n"
"cbuffer K : register(b0) { float4 k; };\n"
"static const float3 LW = float3(0.2126, 0.7152, 0.0722);\n"
"bool cls(int2 p) { int3 c = int3(p, 0); bool r = false;\n"
"  if (N.Load(c).w < 0.08) { if (dot(S.Load(c).rgb, LW) > 0.5) { if (dot(A.Load(c).rgb, LW) < 0.05) r = D.Load(c) > 0; } }\n"
"  return r; }\n"
"bool core(int2 p) { bool r = false;\n"
"  if (cls(p)) { if (cls(p + int2(8, 0)) && cls(p + int2(-8, 0)) && cls(p + int2(0, 8)) && cls(p + int2(0, -8))) {\n"
"    if (cls(p + int2(6, 6)) && cls(p + int2(-6, 6)) && cls(p + int2(6, -6)) && cls(p + int2(-6, -6))) {\n"
"      float d = D.Load(int3(p, 0)); float t = d * 0.01 + k.w;\n"
"      float cx = abs(D.Load(int3(p + int2(8, 0), 0)) + D.Load(int3(p + int2(-8, 0), 0)) - 2.0 * d);\n"
"      float cy = abs(D.Load(int3(p + int2(0, 8), 0)) + D.Load(int3(p + int2(0, -8), 0)) - 2.0 * d);\n"
"      r = cx < t && cy < t; } } }\n"
"  return r; }\n"
"[numthreads(8, 8, 1)] void CSM(uint3 i : SV_DispatchThreadID) {\n"
"  int2 p = int2(i.xy); int3 c = int3(p, 0); float d0 = D.Load(c); float m = d0;\n"
"  m = max(m, D.Load(c, int2(-1, -1))); m = max(m, D.Load(c, int2(0, -1))); m = max(m, D.Load(c, int2(1, -1)));\n"
"  m = max(m, D.Load(c, int2(-1, 0))); m = max(m, D.Load(c, int2(1, 0)));\n"
"  m = max(m, D.Load(c, int2(-1, 1))); m = max(m, D.Load(c, int2(0, 1))); m = max(m, D.Load(c, int2(1, 1)));\n"
"  [branch] if (d0 > 0) { [branch] if (cls(p)) {\n"
"    bool mir = core(p);\n"
"    [loop] for (uint j = 0; j < 25; j++) { [branch] if (!mir) mir = core(p + (int2(int(j % 5u), int(j / 5u)) - 2) * 4); }\n"
"    [branch] if (mir) {\n"
"      float z = 1.0 / (d0 * k.x + k.y);\n"
"      m = max((1.0 / (z + k.z) - k.y) / k.x, 0.0);\n"
"      [loop] for (uint n = 0; n < 9; n++) { int2 q = p + int2(int(n % 3u), int(n / 3u)) - 1; if (!cls(q)) m = max(m, D.Load(int3(q, 0))); } } } }\n"
"  U[i.xy] = m; }\n";
static struct {
    int ready, failed, getidx, tries, next, said; ID3D12RootSignature *rs; ID3D12PipelineState *pso; ID3D12DescriptorHeap *heap; UINT inc;
    volatile LONG64 n, noguide, badguide, nopar;
} MR;
static int mr_pipeline(void) {   /* present thread, at headset output setup, after dc_pipeline */
    HMODULE dcm = LoadLibraryA("d3dcompiler_47.dll");
    typedef HRESULT (WINAPI *compile_t)(const void *, SIZE_T, const char *, const void *, void *, const char *, const char *, UINT, UINT, ID3DBlob **, ID3DBlob **);
    compile_t comp = dcm ? (compile_t)GetProcAddress(dcm, "D3DCompile") : 0;
    typedef HRESULT (WINAPI *ser_t)(const D3D12_ROOT_SIGNATURE_DESC *, D3D_ROOT_SIGNATURE_VERSION, ID3DBlob **, ID3DBlob **);
    HMODULE d3d = GetModuleHandleA("d3d12.dll"); ser_t ser = d3d ? (ser_t)GetProcAddress(d3d, "D3D12SerializeRootSignature") : 0;
    if (!comp || !ser || !O.dev) { logf_("mirrors: no compiler: car mirrors stay flat"); return 0; }
    ID3DBlob *cs = 0, *er = 0, *rsb = 0; int ok = 0; ID3D12RootSignature *rs = 0; ID3D12PipelineState *pso = 0; ID3D12DescriptorHeap *heap = 0;
    if (FAILED(comp(g_mr_hlsl, sizeof g_mr_hlsl - 1, "vrprobe_mirror", 0, 0, "CSM", "cs_5_0", 1u << 15, 0, &cs, &er)) || !cs) {
        logf_("mirrors: the mirror depth shader did not compile (car mirrors stay flat, the rest works as in v65): %s", er ? (const char *)ID3D10Blob_GetBufferPointer(er) : "?"); goto done; }
    D3D12_DESCRIPTOR_RANGE rg[2]; memset(rg, 0, sizeof rg);
    rg[0].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_SRV; rg[0].NumDescriptors = 4; rg[1].RangeType = D3D12_DESCRIPTOR_RANGE_TYPE_UAV; rg[1].NumDescriptors = 1;
    D3D12_ROOT_PARAMETER rp[3]; memset(rp, 0, sizeof rp);
    for (int i = 0; i < 2; i++) { rp[i].ParameterType = D3D12_ROOT_PARAMETER_TYPE_DESCRIPTOR_TABLE; rp[i].DescriptorTable.NumDescriptorRanges = 1; rp[i].DescriptorTable.pDescriptorRanges = &rg[i]; rp[i].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL; }
    rp[2].ParameterType = D3D12_ROOT_PARAMETER_TYPE_32BIT_CONSTANTS; rp[2].Constants.ShaderRegister = 0; rp[2].Constants.RegisterSpace = 0; rp[2].Constants.Num32BitValues = 4; rp[2].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL;
    D3D12_ROOT_SIGNATURE_DESC rsd; memset(&rsd, 0, sizeof rsd); rsd.NumParameters = 3; rsd.pParameters = rp;
    if (er) { ID3D10Blob_Release(er); er = 0; }
    if (FAILED(ser(&rsd, D3D_ROOT_SIGNATURE_VERSION_1, &rsb, &er)) || !rsb ||
        FAILED(ID3D12Device_CreateRootSignature(O.dev, 0, ID3D10Blob_GetBufferPointer(rsb), ID3D10Blob_GetBufferSize(rsb), &IID_ID3D12RootSignature, (void **)&rs)) || !rs) { logf_("mirrors: root signature failed (car mirrors stay flat)"); goto done; }
    D3D12_COMPUTE_PIPELINE_STATE_DESC cd; memset(&cd, 0, sizeof cd); cd.pRootSignature = rs;
    cd.CS.pShaderBytecode = ID3D10Blob_GetBufferPointer(cs); cd.CS.BytecodeLength = ID3D10Blob_GetBufferSize(cs);
    if (FAILED(ID3D12Device_CreateComputePipelineState(O.dev, &cd, &IID_ID3D12PipelineState, (void **)&pso)) || !pso) { logf_("mirrors: pipeline failed (car mirrors stay flat)"); goto done; }
    D3D12_DESCRIPTOR_HEAP_DESC hd; memset(&hd, 0, sizeof hd); hd.Type = D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV; hd.NumDescriptors = MR_SETS * 5; hd.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE;
    if (FAILED(ID3D12Device_CreateDescriptorHeap(O.dev, &hd, &IID_ID3D12DescriptorHeap, (void **)&heap)) || !heap) { logf_("mirrors: heap failed (car mirrors stay flat)"); goto done; }
    MR.rs = rs; MR.pso = pso; MR.heap = heap; MR.inc = ID3D12Device_GetDescriptorHandleIncrementSize(O.dev, D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV);
    ok = 1; MemoryBarrier(); MR.ready = 1;
    logf_("mirrors: mirror depth shader ready. Car mirror glass is given the depth of a point %.0f m behind it (a window); F12 switches windows / flat", (double)MR_DIST);
done:
    if (cs) ID3D10Blob_Release(cs);
    if (er) ID3D10Blob_Release(er);
    if (rsb) ID3D10Blob_Release(rsb);
    if (!ok) { if (pso) ID3D12PipelineState_Release(pso); if (rs) ID3D12RootSignature_Release(rs); }
    return ok;
}
/* the game's upscaler thread, inside depth_capture (DC.lk held), in place of the plain / widening copy into slot sl.
   0 = nothing recorded: the caller makes the copy as before */
static int mr_dispatch(ID3D12GraphicsCommandList *cl, const void *pr, int sl) {
    if (!MR.ready || MR.failed) return 0;
    if (!pr) { MR.nopar++; return 0; }
    ID3D12Resource *dres = (ID3D12Resource *)DC.srcres; if (!dres || (void *)dres != (void *)g_depth_res || sl < 0 || sl >= DSLOTS || !DC.slot[sl]) return 0;
    float nearp = g_ffx_near, farp = g_ffx_far; if (!(nearp > 0.001f) || !(farp > 2.f * nearp)) return 0;
    if (!MR.getidx) {   /* which entry of the parameter object's function table reads a D3D12 resource (as the v66 probe: 9 on the tester's PC, else 14) */
        if (MR.tries >= 20) return 0;
        MR.tries++;
        if (rp_get(pr, 9, "Depth")) MR.getidx = 9; else if (rp_get(pr, 14, "Depth")) MR.getidx = 14;
        if (!MR.getidx) { if (MR.tries == 20) logf_("mirrors: the upscaler's parameter object did not give its depth back in either known layout: car mirrors stay flat"); return 0; }
        logf_("mirrors: the upscaler's parameter object read (resource reads at entry %d)", MR.getidx); }
    static const char *names[4] = { "Depth", "GBuffer.Normals", "DLSS.Input.SpecularAlbedo", "DLSS.Input.DiffuseAlbedo" };
    ID3D12Resource *res[4]; DXGI_FORMAT vf[4]; res[0] = dres;
    for (int i = 1; i < 4; i++) { res[i] = rp_get(pr, MR.getidx, names[i]); if (!res[i]) { MR.noguide++; return 0; } }
    for (int i = 0; i < 4; i++) { D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(res[i]);
        vf[i] = rd.Dimension == D3D12_RESOURCE_DIMENSION_TEXTURE2D && rd.SampleDesc.Count == 1 && (UINT)rd.Width == DC.w && rd.Height == DC.h ? rp_view_fmt(rd.Format, i == 0) : DXGI_FORMAT_UNKNOWN;
        if (vf[i] == DXGI_FORMAT_UNKNOWN) { MR.badguide++;
            if (!MR.said) { MR.said = 1; logf_("mirrors: the upscaler's %s is %llux%u format %d while the depth copy is %ux%u: not usable, car mirrors stay flat while that is so", names[i], (unsigned long long)rd.Width, rd.Height, (int)rd.Format, DC.w, DC.h); }
            return 0; } }
    int set = MR.next; MR.next = (set + 1) % MR_SETS;   /* a set of views of its own for each of the last 16 copies: a list not yet run keeps the views it was recorded with */
    D3D12_CPU_DESCRIPTOR_HANDLE h0 = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(MR.heap); h0.ptr += (SIZE_T)set * 5 * MR.inc;
    for (int i = 0; i < 4; i++) {
        D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = vf[i]; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D; sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
        D3D12_CPU_DESCRIPTOR_HANDLE x = h0; x.ptr += (SIZE_T)i * MR.inc; ID3D12Device_CreateShaderResourceView(O.dev, res[i], &sv, x); }
    { D3D12_UNORDERED_ACCESS_VIEW_DESC uv; memset(&uv, 0, sizeof uv); uv.Format = DXGI_FORMAT_R32_FLOAT; uv.ViewDimension = D3D12_UAV_DIMENSION_TEXTURE2D;
      D3D12_CPU_DESCRIPTOR_HANDLE x = h0; x.ptr += (SIZE_T)4 * MR.inc; ID3D12Device_CreateUnorderedAccessView(O.dev, DC.slot[sl], 0, &uv, x); }
    D3D12_GPU_DESCRIPTOR_HANDLE g0 = ID3D12DescriptorHeap_GetGPUDescriptorHandleForHeapStart(MR.heap), g1; g0.ptr += (UINT64)set * 5 * MR.inc; g1 = g0; g1.ptr += (UINT64)4 * MR.inc;
    float k[4]; k[0] = 1.f / nearp - 1.f / farp; k[1] = 1.f / farp; k[2] = MR_DIST; k[3] = 0.002f / k[0];   /* 1/distance = depth * k0 + k1 (as the eye pass); k3: flatness allowance, in depth units */
    ID3D12GraphicsCommandList_SetDescriptorHeaps(cl, 1, &MR.heap);
    ID3D12GraphicsCommandList_SetComputeRootSignature(cl, MR.rs);
    ID3D12GraphicsCommandList_SetPipelineState(cl, MR.pso);
    ID3D12GraphicsCommandList_SetComputeRootDescriptorTable(cl, 0, g0);
    ID3D12GraphicsCommandList_SetComputeRootDescriptorTable(cl, 1, g1);
    ID3D12GraphicsCommandList_SetComputeRoot32BitConstants(cl, 2, 4, k, 0);
    ID3D12GraphicsCommandList_Dispatch(cl, (DC.w + 7) / 8, (DC.h + 7) / 8, 1);
    InterlockedIncrement64(&MR.n);
    return 1;
}
/* the game's upscaler thread, inside our EvaluateFeature hook, after the depth copy and before DLSS itself */
static void rp_capture(ID3D12GraphicsCommandList *cl, const void *pr) {
    if (!RP.ready || RP.failed || !cl || !pr || !RP.want || RP.state || !DC.devok || DC.failed || !DC.made || DC.resizing) return;
    ID3D12Resource *dres = (ID3D12Resource *)g_depth_res; if (!dres || (void *)dres != DC.srcres) return;
    if (!RP.getidx) {   /* which entry of the parameter object's function table reads a D3D12 resource: MSVC lays overloads out in reverse (9), else 14 */
        static int tries; if (tries >= 20) return; tries++;
        if (rp_get(pr, 9, "Depth")) RP.getidx = 9; else if (rp_get(pr, 14, "Depth")) RP.getidx = 14;
        if (!RP.getidx) { if (tries == 20) { RP.failed = 1; logf_("reflection probe: the upscaler's parameter object did not give its depth back in either known layout: off"); } return; }
        logf_("reflection probe: the upscaler's parameter object read (resource reads at entry %d)", RP.getidx); }
    static const char *names[6] = { 0, "DLSSD.SpecularHitDistance", "GBuffer.Normals", "DLSS.Input.SpecularAlbedo", "DLSS.Input.DiffuseAlbedo", "Color" };
    ID3D12Resource *res[6]; res[0] = dres;
    for (int i = 1; i < 6; i++) res[i] = rp_get(pr, RP.getidx, names[i]);
    if (!res[1]) { RP.nohit++; return; }   /* no hit distance in this call (ray reconstruction off, or this frame fell back): wait for one that has it */
    if (!RP.ta && !rp_make((DC.w + 1) / 2, (DC.h + 1) / 2)) { RP.failed = 1; return; }
    rp_head_t *hd = &RP.hd; memset(hd, 0, sizeof *hd); memcpy(hd->magic, "VRRP", 4); hd->ver = 1; hd->w = RP.w; hd->h = RP.h; hd->pitch = RP.pitch; hd->srcw = DC.w; hd->srch = DC.h;
    D3D12_CPU_DESCRIPTOR_HANDLE h0 = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(RP.heap);
    for (int i = 0; i < 6; i++) {
        D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D; sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
        ID3D12Resource *r = res[i]; DXGI_FORMAT vf = DXGI_FORMAT_UNKNOWN;
        if (r) { D3D12_RESOURCE_DESC rd = ID3D12Resource_GetDesc(r); hd->fmt[i] = (uint32_t)rd.Format; hd->dimw[i] = (uint32_t)rd.Width; hd->dimh[i] = rd.Height;
            if (rd.Dimension == D3D12_RESOURCE_DIMENSION_TEXTURE2D && rd.SampleDesc.Count == 1) vf = rp_view_fmt(rd.Format, i == 0); }
        if (vf == DXGI_FORMAT_UNKNOWN) { r = 0; vf = i == 0 || i == 1 ? DXGI_FORMAT_R16_FLOAT : DXGI_FORMAT_R16G16B16A16_FLOAT; }   /* not there or not readable: an empty view, the shader reads 0 */
        else if (i > 0) hd->present |= 1u << (i - 1);
        sv.Format = vf;
        D3D12_CPU_DESCRIPTOR_HANDLE x = h0; x.ptr += (SIZE_T)i * RP.inc; ID3D12Device_CreateShaderResourceView(O.dev, r, &sv, x); }
    if (!hd->fmt[0] || !(hd->present & 1)) { RP.nohit++; return; }
    if (rp_get(pr, RP.getidx, "GBuffer.Roughness")) hd->present |= 1u << 5;
    hd->nearp = g_ffx_near; hd->farp = g_ffx_far; hd->fov = g_ffx_fov; hd->jit[0] = g_ffx_jit[0]; hd->jit[1] = g_ffx_jit[1]; hd->frame = g_ffx_calls; hd->tick = GetTickCount64(); hd->trigger = (uint32_t)RP.want;
    { SYSTEMTIME st; GetLocalTime(&st); memcpy(hd->st, &st, sizeof hd->st); }
    D3D12_GPU_DESCRIPTOR_HANDLE g0 = ID3D12DescriptorHeap_GetGPUDescriptorHandleForHeapStart(RP.heap), g1 = g0; g1.ptr += (UINT64)6 * RP.inc;
    ID3D12GraphicsCommandList_SetDescriptorHeaps(cl, 1, &RP.heap);
    ID3D12GraphicsCommandList_SetComputeRootSignature(cl, RP.rs);
    ID3D12GraphicsCommandList_SetPipelineState(cl, RP.pso);
    ID3D12GraphicsCommandList_SetComputeRootDescriptorTable(cl, 0, g0);
    ID3D12GraphicsCommandList_SetComputeRootDescriptorTable(cl, 1, g1);
    ID3D12GraphicsCommandList_Dispatch(cl, (RP.w + 7) / 8, (RP.h + 7) / 8, 1);
    D3D12_RESOURCE_BARRIER b[2]; memset(b, 0, sizeof b);
    for (int i = 0; i < 2; i++) { b[i].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; b[i].Transition.pResource = i ? RP.tb : RP.ta; b[i].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
        b[i].Transition.StateBefore = D3D12_RESOURCE_STATE_UNORDERED_ACCESS; b[i].Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_SOURCE; }
    ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, b);
    for (int i = 0; i < 2; i++) { D3D12_TEXTURE_COPY_LOCATION cd, cs; memset(&cd, 0, sizeof cd); memset(&cs, 0, sizeof cs);
        cd.pResource = RP.rb; cd.Type = D3D12_TEXTURE_COPY_TYPE_PLACED_FOOTPRINT; cd.PlacedFootprint.Offset = i ? RP.off2 : 0;
        cd.PlacedFootprint.Footprint.Format = DXGI_FORMAT_R16G16B16A16_FLOAT; cd.PlacedFootprint.Footprint.Width = RP.w; cd.PlacedFootprint.Footprint.Height = RP.h; cd.PlacedFootprint.Footprint.Depth = 1; cd.PlacedFootprint.Footprint.RowPitch = RP.pitch;
        cs.pResource = i ? RP.tb : RP.ta; cs.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
        ID3D12GraphicsCommandList_CopyTextureRegion(cl, &cd, 0, 0, 0, &cs, 0); }
    for (int i = 0; i < 2; i++) { b[i].Transition.StateBefore = D3D12_RESOURCE_STATE_COPY_SOURCE; b[i].Transition.StateAfter = D3D12_RESOURCE_STATE_UNORDERED_ACCESS; }
    ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, b);
    RP.list = cl; RP.ms = GetTickCount64(); RP.want = 0; MemoryBarrier(); RP.state = 1;
}
/* key thread, every 10 ms: F12, the samples taken by itself, and the file of a sample whose list has run */
static void rp_poll(int focus) {
    if (!RP.ready || RP.failed) return;
    uint64_t now = GetTickCount64();
    static int f12was = -1; int f12 = focus && (GetAsyncKeyState(VK_F12) & 0x8000) != 0; if (f12was < 0) f12was = f12;
    if (f12 && !f12was && (GetAsyncKeyState(VK_CONTROL) & 0x8000) != 0) {   /* v67: Ctrl+F12 (F12 alone switches the mirrors) */
        if (RP.nkey >= RP_MAXKEY) logf_("key Ctrl+F12: all %d reflection samples are taken already", RP_MAXKEY);
        else if (RP.state || RP.want) logf_("key Ctrl+F12: the sample before this one is still being written: press again in a second");
        else { RP.nkey++; RP.wantms = now; RP.want = 1; logf_("key Ctrl+F12: reflection sample %d of %d asked for", RP.nkey, RP_MAXKEY); } }
    f12was = f12;
    if (!RP.state && !RP.want && RP.nauto < RP_MAXAUTO && now - RP.lastauto > 60000 && g_vr_live) { RP.lastauto = now; RP.nauto++; RP.wantms = now; RP.want = 2; }
    if (RP.want && !RP.state && now - RP.wantms > 3000) { LONG w = RP.want; RP.want = 0;
        if (w == 1) { RP.nkey--; logf_("reflection probe: no hit distance in the upscaler's calls for 3 s (%lld calls without it): nothing recorded. Is ray reconstruction on and a game picture showing?", (long long)RP.nohit); }
        else RP.nauto--; }
    LONG s = RP.state;
    if (s == 1 && now - RP.ms > 3000) { RP.lost++; RP.state = 0; logf_("reflection probe: a sample's list was not seen running: dropped"); return; }
    if (s != 2 || now - RP.ms < 400) return;
    rp_head_t *hd = &RP.hd; hd->index = (uint32_t)RP.nfile;
    char path[MAX_PATH], nm[40]; strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); snprintf(nm, sizeof nm, "vrprobe-refl-%02d.bin", RP.nfile); strcpy(sl ? sl + 1 : path, nm);
    HANDLE f = CreateFileA(path, GENERIC_WRITE, FILE_SHARE_READ, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, 0); DWORD wr = 0; int okw = 0;
    if (f != INVALID_HANDLE_VALUE) { DWORD half = (DWORD)((UINT64)RP.pitch * RP.h); okw = WriteFile(f, hd, sizeof *hd, &wr, 0) && WriteFile(f, RP.map, half, &wr, 0) && WriteFile(f, RP.map + RP.off2, half, &wr, 0); CloseHandle(f); }
    /* a first look for the log: the hit distance's values over the picture and at its middle */
    double sum = 0; float mn = 1e30f, mx = -1e30f; unsigned n = 0, nz = 0, nbig = 0, nneg = 0, nmir = 0;
    for (UINT y = 0; y < RP.h; y += 2) { const unsigned short *row = (const unsigned short *)(RP.map + (size_t)y * RP.pitch);
        for (UINT x = 0; x < RP.w; x += 2) { unsigned short hh = row[x * 4]; float v = half_f(hh & 0x7fff); if (hh & 0x8000) { v = -v; nneg++; }
            n++; if (v == 0.f) nz++; else if (v >= 65000.f) nbig++; else { sum += v; if (v < mn) mn = v; if (v > mx) mx = v; }
            if (half_f(row[x * 4 + 1] & 0x7fff) < 0.1f && half_f(row[x * 4 + 2] & 0x7fff) > 0.5f) nmir++; } }
    const unsigned short *mid = (const unsigned short *)(RP.map + (size_t)(RP.h / 2) * RP.pitch) + (RP.w / 2) * 4; unsigned nv = n - nz - nbig;
    logf_("reflection probe: sample %d %s (%s; frame %lld; %ux%u; given: hit %s %ux%u fmt %u, normals %s fmt %u, specular %s, albedo %s, colour %s fmt %u, depth fmt %u; roughness %s). Hit distance over the picture: %u%% zero, %u%% at the top of the range, %u%% negative, the rest %.3f to %.3f, mean %.3f; mirror-like pixels (roughness under 0.1, specular over 0.5) %u%%; middle pixel: hit %.3f roughness %.3f specular %.3f depth %.5f",
          RP.nfile, okw ? "written" : "COULD NOT BE WRITTEN", hd->trigger == 1 ? "F12" : "by itself", (long long)hd->frame, RP.w, RP.h, hd->present & 1 ? "yes" : "no", hd->dimw[1], hd->dimh[1], hd->fmt[1], hd->present & 2 ? "yes" : "no", hd->fmt[2],
          hd->present & 4 ? "yes" : "no", hd->present & 8 ? "yes" : "no", hd->present & 16 ? "yes" : "no", hd->fmt[5], hd->fmt[0], hd->present & 32 ? "given apart" : "in the normals",
          n ? nz * 100 / n : 0, n ? nbig * 100 / n : 0, n ? nneg * 100 / n : 0, nv ? mn : 0.f, nv ? mx : 0.f, nv ? (float)(sum / nv) : 0.f, n ? nmir * 100 / n : 0,
          half_f(mid[0] & 0x7fff), half_f(mid[1] & 0x7fff), half_f(mid[2] & 0x7fff), half_f(mid[3] & 0x7fff));
    if (okw) { RP.nfile++; RP.taken++; if (hd->trigger == 1) MessageBeep(MB_OK); }
    RP.state = 0;
}
static __thread int t_inngx;
static int32_t hk_ngx_eval(ID3D12GraphicsCommandList *cl, const void *fh, const void *pr, void *cb) {
    if (t_inngx) return g_ngx_orig(cl, fh, pr, cb);
    t_inngx = 1;
    if (!UIP.state && cl) uip_install(cl);   /* v39 */
    if (t_inffx) { InterlockedIncrement64(&DC.inside); depth_capture(cl, pr); }
    else { LONG64 o = InterlockedIncrement64(&DC.outside); static LONG64 lastf = -1; LONG64 fc = g_ffx_calls;
        /* LarpCity may call DLSS later, on another thread: then copy at the first DLSS call after each upscaler call */
        if (DC.inside == 0 && o > 60 && fc != lastf) { lastf = fc; depth_capture(cl, pr); } }
    if (RP.want) rp_capture(cl, pr);   /* v66 */
    int32_t r = g_ngx_orig(cl, fh, pr, cb);
    UIP.post = 1;   /* v39: from here to the present: after the upscale */
    t_inngx = 0; return r;
}
static void ngx_code_hook(void) {   /* fallback: a 14-byte absolute jump over the first three instructions of EvaluateFeature */
    static const uint8_t want[15] = { 0x48, 0x89, 0x5c, 0x24, 0x08, 0x48, 0x89, 0x6c, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18 };
    uint8_t *f = g_ngx_fn;
    if (!f || memcmp(f, want, 15)) { if (f) dump_bytes("NGX EvaluateFeature", f); logf_("3D depth: NGX EvaluateFeature does not start as expected: not hooked, 3D off"); g_ngx_state = -1; return; }
    uint8_t *tr = (uint8_t *)VirtualAlloc(0, 4096, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE);
    if (!tr) { logf_("3D depth: no memory for the NGX hook"); g_ngx_state = -1; return; }
    memcpy(tr, f, 15); tr[15] = 0xff; tr[16] = 0x25; *(uint32_t *)(tr + 17) = 0; *(void **)(tr + 21) = (void *)(f + 15);
    FlushInstructionCache(GetCurrentProcess(), tr, 64);
    uint8_t patch[14] = { 0xff, 0x25, 0, 0, 0, 0 }; *(void **)(patch + 6) = (void *)hk_ngx_eval;
    DWORD old; if (!VirtualProtect(f, 16, PAGE_EXECUTE_READWRITE, &old)) { logf_("3D depth: VirtualProtect on NGX failed %lu", GetLastError()); g_ngx_state = -1; return; }
    g_ngx_orig = (ngx_eval_t)tr; MemoryBarrier();
    static HANDLE hs[2048]; int nh = 0, done = 0;
    for (int tries = 0; tries < 50 && !done; tries++) {
        if (suspend_all(hs, 2048, &nh, (uintptr_t)f, (uintptr_t)f + 15)) { memcpy(f, patch, 14); done = 1; }
        resume_all(hs, nh); if (!done) Sleep(1); }
    VirtualProtect(f, 16, old, &old); FlushInstructionCache(GetCurrentProcess(), f, 16);
    g_ngx_state = done ? 2 : -1;
    logf_("3D depth: NGX EvaluateFeature %s", done ? "hooked in its code" : "could not be hooked (no safe moment)");
}
static void ngx_hook_try(void) {   /* key thread, every 5 s until done */
    if (g_ngx_state == 1 && DC.inside + DC.outside == 0 && g_ffx_calls - g_ngx_ffx0 > 300) {
        logf_("3D depth: no DLSS calls came through LarpCity's pointer in %lld frames: hooking the function itself", (long long)(g_ffx_calls - g_ngx_ffx0));
        ngx_code_hook(); return; }
    if (g_ngx_state != 0) return;
    HMODULE ng = GetModuleHandleA("_nvngx.dll"); if (!ng) return;
    uint8_t *f = (uint8_t *)GetProcAddress(ng, "NVSDK_NGX_D3D12_EvaluateFeature");
    if (!f) { logf_("3D depth: _nvngx.dll has no NVSDK_NGX_D3D12_EvaluateFeature: 3D off"); g_ngx_state = -1; return; }
    g_ngx_fn = f; g_ngx_orig = (ngx_eval_t)f; MemoryBarrier();
    HMODULE lx = GetModuleHandleA(NULL); IMAGE_DOS_HEADER *dh = (IMAGE_DOS_HEADER *)lx; IMAGE_NT_HEADERS64 *nh = (IMAGE_NT_HEADERS64 *)((uint8_t *)lx + dh->e_lfanew);
    IMAGE_SECTION_HEADER *sh = IMAGE_FIRST_SECTION(nh); int sw = 0;
    for (int k = 0; k < nh->FileHeader.NumberOfSections; k++) { if (!(sh[k].Characteristics & IMAGE_SCN_MEM_WRITE)) continue;
        void **a = (void **)((uint8_t *)lx + sh[k].VirtualAddress); size_t nq = sh[k].Misc.VirtualSize / 8;
        for (size_t q = 0; q < nq && sw < 4; q++) if (a[q] == (void *)f) {
            DWORD old; int prot = VirtualProtect(&a[q], 8, PAGE_READWRITE, &old);
            if (InterlockedCompareExchangePointer(&a[q], (void *)hk_ngx_eval, (void *)f) == (void *)f) { sw++;
                logf_("3D depth: LarpCity's DLSS call pointer at larp.exe +0x%llx now goes through vrprobe", (unsigned long long)((uint8_t *)&a[q] - (uint8_t *)lx)); }
            if (prot) VirtualProtect(&a[q], 8, old, &old); } }
    if (sw) { g_ngx_state = 1; g_ngx_ffx0 = g_ffx_calls; } else { logf_("3D depth: LarpCity keeps no pointer to EvaluateFeature: hooking the function itself"); ngx_code_hook(); }
}
static DWORD WINAPI vr_thread(LPVOID unused);
/* first frame: device, queue, copies of the game picture, eye images, shader; then start the VR thread */
static int out_setup(IDXGISwapChain *sc, ID3D12Resource *bb) {
    D3D12_RESOURCE_DESC bd = ID3D12Resource_GetDesc(bb);
    if (O.ok) {
        if (O.sc == sc && O.bw == (UINT)bd.Width && O.bh == bd.Height && O.fmt == bd.Format) return 1;
        if (O.sc != sc && (UINT)bd.Width * bd.Height <= O.bw * O.bh) return -1;   /* another, smaller swapchain */
        logf_("headset output: the game picture changed to %ux%u format %d; headset output stays off until the game restarts", (UINT)bd.Width, bd.Height, (int)bd.Format);
        return 0;
    }
    if (FAILED(ID3D12Resource_GetDevice(bb, &IID_ID3D12Device, (void **)&O.dev))) { logf_("headset output: no device"); return 0; }
    if (FAILED(IDXGISwapChain_GetDevice(sc, &IID_ID3D12CommandQueue, (void **)&O.q)) || !O.q) {
        O.q = 0;
        ID3D12CommandQueue *lq = t_lastq;
        if (lq) { ID3D12Device *qd = 0;
            if (SUCCEEDED(ID3D12CommandQueue_GetDevice(lq, &IID_ID3D12Device, (void **)&qd)) && qd == O.dev) { O.q = lq; ID3D12CommandQueue_AddRef(lq); }
            if (qd) ID3D12Device_Release(qd); }
        if (!O.q) { static int warned; if (!warned++) logf_("headset output: no D3D12 queue yet (direct queues seen: %ld); will retry", g_ndirect); ID3D12Device_Release(O.dev); O.dev = 0; return -1; }
        logf_("headset output: using the game's last direct queue %p", O.q);
    }
    O.fmt = bd.Format; O.bw = (UINT)bd.Width; O.bh = bd.Height; O.sc = sc;
    for (int i = 0; i < 3; i++) {
        if (FAILED(ID3D12Device_CreateCommandAllocator(O.dev, D3D12_COMMAND_LIST_TYPE_DIRECT, &IID_ID3D12CommandAllocator, (void **)&O.palloc[i])) ||
            FAILED(ID3D12Device_CreateCommandAllocator(O.dev, D3D12_COMMAND_LIST_TYPE_DIRECT, &IID_ID3D12CommandAllocator, (void **)&O.valloc[i]))) { logf_("headset output: allocator failed"); return 0; }
        if (!(O.src[i] = mk_tex(O.bw, O.bh, O.fmt, 0))) return 0;
    }
    if (FAILED(ID3D12Device_CreateCommandList(O.dev, 0, D3D12_COMMAND_LIST_TYPE_DIRECT, O.palloc[0], 0, &IID_ID3D12GraphicsCommandList, (void **)&O.pcl)) ||
        FAILED(ID3D12Device_CreateCommandList(O.dev, 0, D3D12_COMMAND_LIST_TYPE_DIRECT, O.valloc[0], 0, &IID_ID3D12GraphicsCommandList, (void **)&O.vcl))) { logf_("headset output: command list failed"); return 0; }
    ID3D12GraphicsCommandList_Close(O.pcl); ID3D12GraphicsCommandList_Close(O.vcl);
    if (FAILED(ID3D12Device_CreateFence(O.dev, 0, D3D12_FENCE_FLAG_NONE, &IID_ID3D12Fence, (void **)&O.pfence)) ||
        FAILED(ID3D12Device_CreateFence(O.dev, 0, D3D12_FENCE_FLAG_NONE, &IID_ID3D12Fence, (void **)&O.vfence))) { logf_("headset output: fence failed"); return 0; }
    O.vev = CreateEventA(0, FALSE, FALSE, 0);
    {   /* v16: the headset work gets its own high-priority queue, so it never waits behind the game's frame */
        D3D12_COMMAND_QUEUE_DESC qd; memset(&qd, 0, sizeof qd); qd.Type = D3D12_COMMAND_LIST_TYPE_DIRECT; qd.Priority = D3D12_COMMAND_QUEUE_PRIORITY_HIGH;
        if (FAILED(ID3D12Device_CreateCommandQueue(O.dev, &qd, &IID_ID3D12CommandQueue, (void **)&O.vq))) {
            qd.Priority = D3D12_COMMAND_QUEUE_PRIORITY_NORMAL;
            if (FAILED(ID3D12Device_CreateCommandQueue(O.dev, &qd, &IID_ID3D12CommandQueue, (void **)&O.vq))) { logf_("headset output: own queue failed"); return 0; }
            logf_("headset output: own queue at normal priority (high refused)");
        }
    }
    /* headset eye images at SteamVR's recommended size */
    uint32_t rw = 0, rh = 0;
    ((void (*)(uint32_t *, uint32_t *))g_vrsys[0])(&rw, &rh);
    if (rw < 512 || rh < 512) { rw = 2000; rh = 2040; }
    if (rw > 4096) rw = 4096; if (rh > 4096) rh = 4096;
    O.ew = rw; O.eh = rh;
    typedef void (*projraw_t)(int32_t eye, float *l, float *r, float *t, float *b);
    for (int e = 0; e < 2; e++) ((projraw_t)g_vrsys[2])(e, &O.L[e], &O.R[e], &O.T[e], &O.B[e]);
    for (int s = 0; s < 3; s++) for (int e = 0; e < 2; e++) if (!(O.eye[s][e] = mk_tex(O.ew, O.eh, O.fmt, 1))) return 0;
    D3D12_DESCRIPTOR_HEAP_DESC hd; memset(&hd, 0, sizeof hd);
    hd.Type = D3D12_DESCRIPTOR_HEAP_TYPE_RTV; hd.NumDescriptors = 10;   /* v44: 8 = the scene without the HUD */
    if (FAILED(ID3D12Device_CreateDescriptorHeap(O.dev, &hd, &IID_ID3D12DescriptorHeap, (void **)&O.rtvh))) { logf_("headset output: RTV heap failed"); return 0; }
    hd.Type = D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV; hd.NumDescriptors = 16; hd.Flags = D3D12_DESCRIPTOR_HEAP_FLAG_SHADER_VISIBLE;   /* v35: 0-2 pictures, 3-6 depth, 7-8 3D eye pictures; v44: 9-12 HUD copies, 13 scene without the HUD, 14 HUD for the eye pass */
    if (FAILED(ID3D12Device_CreateDescriptorHeap(O.dev, &hd, &IID_ID3D12DescriptorHeap, (void **)&O.srvh))) { logf_("headset output: SRV heap failed"); return 0; }
    O.rtvinc = ID3D12Device_GetDescriptorHandleIncrementSize(O.dev, D3D12_DESCRIPTOR_HEAP_TYPE_RTV);
    O.srvinc = ID3D12Device_GetDescriptorHandleIncrementSize(O.dev, D3D12_DESCRIPTOR_HEAP_TYPE_CBV_SRV_UAV);
    D3D12_CPU_DESCRIPTOR_HANDLE h; h = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(O.rtvh);
    for (int s = 0; s < 3; s++) for (int e = 0; e < 2; e++) { D3D12_CPU_DESCRIPTOR_HANDLE x = h; x.ptr += (SIZE_T)(s * 2 + e) * O.rtvinc; ID3D12Device_CreateRenderTargetView(O.dev, O.eye[s][e], 0, x); }
    h = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(O.srvh);
    for (int i = 0; i < 3; i++) {
        D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv);
        sv.Format = O.fmt; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D; sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
        D3D12_CPU_DESCRIPTOR_HANDLE x = h; x.ptr += (SIZE_T)i * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, O.src[i], &sv, x);
    }
    if (!out_pipeline()) return 0;
    {   /* v35: the two 3D eye pictures (game picture size), null views for the depth slots until the first copy, eye offsets */
        D3D12_CPU_DESCRIPTOR_HANDLE hs = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(O.srvh), hr2 = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(O.rtvh);
        for (int i = 0; i < 4; i++) { D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = DXGI_FORMAT_R32_FLOAT; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
            sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
            D3D12_CPU_DESCRIPTOR_HANDLE y = hs; y.ptr += (SIZE_T)(3 + i) * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, 0, &sv, y); }
        O.stok = 0; g_aer_ready = 0;
        for (int e = 0; e < 2; e++) {   /* v37: made even without the 3D shader (AER copies each eye's picture into them) */
            if (!(O.st[e] = mk_tex(O.bw, O.bh, O.fmt, 1))) { O.psost = 0; O.st[0] = O.st[1] = 0; break; }
            D3D12_CPU_DESCRIPTOR_HANDLE r = hr2; r.ptr += (SIZE_T)(6 + e) * O.rtvinc; ID3D12Device_CreateRenderTargetView(O.dev, O.st[e], 0, r);
            D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = O.fmt; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
            sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
            D3D12_CPU_DESCRIPTOR_HANDLE y = hs; y.ptr += (SIZE_T)(7 + e) * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, O.st[e], &sv, y); }
        O.stok = O.st[0] && O.st[1]; g_aer_ready = O.stok;
        {   /* v44: HUD layer: empty views first (9-14), then the scene without the HUD (a render target), the HUD kept for the eye pass, our fence */
            for (int i = 9; i <= 15; i++) { D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = O.fmt; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
                sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
                D3D12_CPU_DESCRIPTOR_HANDLE y = hs; y.ptr += (SIZE_T)i * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, 0, &sv, y); }
            int hok = 0;
            if (!O.psoc) logf_("HUD layer: off (no HUD-removal shader): the HUD stays in the game picture");
            else if ((O.fmt != DXGI_FORMAT_R8G8B8A8_UNORM && O.fmt != DXGI_FORMAT_B8G8R8A8_UNORM)) logf_("HUD layer: off (the game picture's format %d is not plain 8-bit): the HUD stays in the game picture", (int)O.fmt);
            else if (!(O.cln = mk_tex(O.bw, O.bh, O.fmt, 1)) || !(O.hud = mk_tex(O.bw, O.bh, O.fmt, 0)) ||
                     FAILED(ID3D12Device_CreateFence(O.dev, 0, D3D12_FENCE_FLAG_NONE, &IID_ID3D12Fence, (void **)&UL.fence)) || !UL.fence) logf_("HUD layer: off (textures or fence failed): the HUD stays in the game picture");
            else {
                D3D12_CPU_DESCRIPTOR_HANDLE r = hr2; r.ptr += (SIZE_T)8 * O.rtvinc; ID3D12Device_CreateRenderTargetView(O.dev, O.cln, 0, r);
                D3D12_SHADER_RESOURCE_VIEW_DESC sv; memset(&sv, 0, sizeof sv); sv.Format = O.fmt; sv.ViewDimension = D3D12_SRV_DIMENSION_TEXTURE2D;
                sv.Shader4ComponentMapping = D3D12_DEFAULT_SHADER_4_COMPONENT_MAPPING; sv.Texture2D.MipLevels = 1;
                D3D12_CPU_DESCRIPTOR_HANDLE y = hs; y.ptr += (SIZE_T)13 * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, O.cln, &sv, y);
                y = hs; y.ptr += (SIZE_T)14 * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, O.hud, &sv, y);
                if (O.psohd) {   /* v61: the small map (render target 9, view 15) */
                    O.hdw = (O.bw + 7) / 8; O.hdh = (O.bh + 7) / 8;
                    if ((O.hd = mk_tex(O.hdw, O.hdh, DXGI_FORMAT_R16G16B16A16_FLOAT, 1))) {
                        r = hr2; r.ptr += (SIZE_T)9 * O.rtvinc; ID3D12Device_CreateRenderTargetView(O.dev, O.hd, 0, r);
                        sv.Format = DXGI_FORMAT_R16G16B16A16_FLOAT; y = hs; y.ptr += (SIZE_T)15 * O.srvinc; ID3D12Device_CreateShaderResourceView(O.dev, O.hd, &sv, y);
                        logf_("HUD middle: small map %ux%u ready: in the lined-up HUD each piece in the middle is drawn by the 3D pass at one depth", O.hdw, O.hdh);
                        {   /* v63: two buffers the small map is copied into, read one picture later */
                            D3D12_HEAP_PROPERTIES hp; memset(&hp, 0, sizeof hp); hp.Type = D3D12_HEAP_TYPE_READBACK;
                            O.hdrp = (O.hdw * 8 + 255) & ~255u;
                            D3D12_RESOURCE_DESC rd; memset(&rd, 0, sizeof rd); rd.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER; rd.Width = (UINT64)O.hdrp * O.hdh; rd.Height = 1; rd.DepthOrArraySize = 1; rd.MipLevels = 1; rd.SampleDesc.Count = 1; rd.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
                            int okb = 1;
                            for (int i = 0; i < 2; i++) { void *mp = 0;
                                if (FAILED(ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &rd, D3D12_RESOURCE_STATE_COPY_DEST, 0, &IID_ID3D12Resource, (void **)&O.hdrb[i])) || !O.hdrb[i] ||
                                    FAILED(ID3D12Resource_Map(O.hdrb[i], 0, 0, &mp)) || !mp) { okb = 0; break; }
                                O.hdmap[i] = (unsigned char *)mp; }
                            if (!okb) { O.hdmap[0] = O.hdmap[1] = 0; logf_("HUD menus: no read-back buffer: a full-screen menu is not told from the HUD (its middle stays at true size)"); }
                            else logf_("HUD menus: when the HUD layer is a full-screen menu (its average alpha over 50%%), the whole menu is shown as one flat piece, 70 deg wide, with no true-size middle"); } }
                    else logf_("HUD middle: small map texture failed: the middle of the HUD is drawn flat"); }
                hok = 1; }
            for (int i = 0; i < 3; i++) O.srcui[i] = -1;
            MemoryBarrier(); O.hudok = hok; }
        typedef struct { float m[3][4]; } hm34_t; typedef hm34_t (*eth_t)(int32_t eye);
        for (int e = 0; e < 2; e++) { hm34_t t = ((eth_t)g_vrsys[4])(e); float x = t.m[0][3], y = t.m[1][3], z = t.m[2][3];
            if (fabsf(x) > 0.015f && fabsf(x) < 0.05f && fabsf(y) < 0.03f && fabsf(z) < 0.05f && (e ? x > 0 : x < 0)) { g_eye_off[e][0] = x; g_eye_off[e][1] = y; g_eye_off[e][2] = z; }
            else logf_("3D depth: SteamVR's eye %d offset (%.4f, %.4f, %.4f) looks wrong: using %.4f", e, x, y, z, g_eye_off[e][0]); }
        logf_("3D depth: eye offsets left (%.4f, %.4f, %.4f) right (%.4f, %.4f, %.4f) m: IPD %.1f mm", g_eye_off[0][0], g_eye_off[0][1], g_eye_off[0][2],
              g_eye_off[1][0], g_eye_off[1][1], g_eye_off[1][2], (g_eye_off[1][0] - g_eye_off[0][0]) * 1000.f);
        if (O.psost) { dc_pipeline(); rp_pipeline(); mr_pipeline(); }   /* v66, v67 */
        uip_setup();   /* v39 */
        for (int i = 0; i < 3; i++) O.srcds[i] = -1;
        if (O.psost) {   /* v36: timestamps around the 3D pass, read back when that command list is done */
            D3D12_QUERY_HEAP_DESC qh; memset(&qh, 0, sizeof qh); qh.Type = D3D12_QUERY_HEAP_TYPE_TIMESTAMP; qh.Count = 6;
            D3D12_HEAP_PROPERTIES hp; memset(&hp, 0, sizeof hp); hp.Type = D3D12_HEAP_TYPE_READBACK;
            D3D12_RESOURCE_DESC bd2; memset(&bd2, 0, sizeof bd2); bd2.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER; bd2.Width = 64; bd2.Height = 1; bd2.DepthOrArraySize = 1; bd2.MipLevels = 1;
            bd2.SampleDesc.Count = 1; bd2.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
            if (SUCCEEDED(ID3D12Device_CreateQueryHeap(O.dev, &qh, &IID_ID3D12QueryHeap, (void **)&O.tsq)) &&
                SUCCEEDED(ID3D12Device_CreateCommittedResource(O.dev, &hp, D3D12_HEAP_FLAG_NONE, &bd2, D3D12_RESOURCE_STATE_COPY_DEST, 0, &IID_ID3D12Resource, (void **)&O.tsrb)) &&
                SUCCEEDED(ID3D12Resource_Map(O.tsrb, 0, 0, (void **)&O.tsmap)) && SUCCEEDED(ID3D12CommandQueue_GetTimestampFrequency(O.vq, &O.tsfreq)) && O.tsfreq) { }
            else { O.tsmap = 0; logf_("3D depth: no GPU timestamps (the 3D pass time will not be logged)"); }
        }
    }
    InitializeCriticalSection(&O.lk); O.latest = -1; O.vrusing = -1;
    O.ok = 1;
    logf_("headset output ready (v44): game %ux%u format %d; headset eye images %ux%u, tangents L %.2f/%.2f R %.2f/%.2f T %.2f/%.2f B %.2f/%.2f; SteamVR timing on its own thread",
          O.bw, O.bh, (int)O.fmt, O.ew, O.eh, O.L[0], O.L[1], O.R[0], O.R[1], O.T[0], O.T[1], O.B[0], O.B[1]);
    HANDLE t = CreateThread(0, 0, vr_thread, 0, 0, 0); if (t) CloseHandle(t);
    return 1;
}
static void *g_sc_ignore[8]; static int g_nignore;
/* present thread: copy the picture being presented; never waits on SteamVR */
static void out_frame(IDXGISwapChain *sc) {
    if (!g_out_on || !g_vr_live || !g_vrcomp || !g_vrsys || O.failed) return;
    for (int i = 0; i < g_nignore; i++) if (g_sc_ignore[i] == sc) return;
    static void *seen[8]; static int nseen; int isnew = 1;
    for (int i = 0; i < nseen; i++) if (seen[i] == sc) isnew = 0;
    if (isnew && nseen < 8) seen[nseen++] = sc;
    if (isnew) {
        DXGI_SWAP_CHAIN_DESC sd; memset(&sd, 0, sizeof sd); IDXGISwapChain_GetDesc(sc, &sd);
        ID3D12Resource *t = 0;
        int d12 = SUCCEEDED(IDXGISwapChain_GetBuffer(sc, 0, &IID_ID3D12Resource, (void **)&t)) && t;
        if (t) ID3D12Resource_Release(t);
        logf_("headset output: swapchain %p %ux%u format %d buffers %u: %s", sc, sd.BufferDesc.Width, sd.BufferDesc.Height, (int)sd.BufferDesc.Format, sd.BufferCount, d12 ? "D3D12" : "not D3D12: ignored");
        if (!d12 || (O.sc && sd.BufferDesc.Width * sd.BufferDesc.Height < O.bw * O.bh)) { if (g_nignore < 8) g_sc_ignore[g_nignore++] = sc; return; }
    }
    IDXGISwapChain3 *sc3 = 0;
    if (FAILED(IDXGISwapChain_QueryInterface(sc, &IID_IDXGISwapChain3, (void **)&sc3))) { logf_("headset output: no IDXGISwapChain3"); O.failed = 1; return; }
    UINT bi = IDXGISwapChain3_GetCurrentBackBufferIndex(sc3);
    ID3D12Resource *bb = 0;
    HRESULT hr = IDXGISwapChain3_GetBuffer(sc3, bi, &IID_ID3D12Resource, (void **)&bb);
    IDXGISwapChain3_Release(sc3);
    if (FAILED(hr) || !bb) { logf_("headset output: GetBuffer failed 0x%lx", hr); O.failed = 1; return; }
    uip_note_sc(bb);   /* v39 */
    int su = out_setup(sc, bb);
    if (su < 0) { ID3D12Resource_Release(bb); return; }
    if (!su) { ID3D12Resource_Release(bb); O.failed = 1; logf_("headset output: off for this session"); return; }
    int k = O.pframe % 3;
    if (O.pfval[k] && ID3D12Fence_GetCompletedValue(O.pfence) < O.pfval[k]) { O.skips++; ID3D12Resource_Release(bb); return; }   /* GPU behind: skip, never wait */
    O.pframe++;
    EnterCriticalSection(&O.lk);
    int slot = 0; while (slot == O.latest || slot == O.vrusing) slot++;
    LeaveCriticalSection(&O.lk);
    /* v18: never make the game's GPU queue wait on ours (v17 froze the game for 14 s when SteamVR hung): if the
       headset hasn't finished reading this slot, skip this copy */
    if (O.vread[slot] && ID3D12Fence_GetCompletedValue(O.vfence) < O.vread[slot]) { O.pframe--; O.busy++; ID3D12Resource_Release(bb); return; }
    ID3D12CommandAllocator_Reset(O.palloc[k]);
    ID3D12GraphicsCommandList_Reset(O.pcl, O.palloc[k], 0);
    D3D12_RESOURCE_BARRIER b[2]; memset(b, 0, sizeof b);
    b[0].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; b[0].Transition.pResource = bb; b[0].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    b[0].Transition.StateBefore = D3D12_RESOURCE_STATE_PRESENT; b[0].Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_SOURCE;
    b[1].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; b[1].Transition.pResource = O.src[slot]; b[1].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    b[1].Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; b[1].Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_DEST;
    ID3D12GraphicsCommandList_ResourceBarrier(O.pcl, 2, b);
    D3D12_TEXTURE_COPY_LOCATION dst, src; memset(&dst, 0, sizeof dst); memset(&src, 0, sizeof src);
    dst.pResource = O.src[slot]; dst.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
    src.pResource = bb; src.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
    ID3D12GraphicsCommandList_CopyTextureRegion(O.pcl, &dst, 0, 0, 0, &src, 0);
    for (int i = 0; i < 2; i++) { D3D12_RESOURCE_STATES t = b[i].Transition.StateBefore; b[i].Transition.StateBefore = b[i].Transition.StateAfter; b[i].Transition.StateAfter = t; }
    ID3D12GraphicsCommandList_ResourceBarrier(O.pcl, 2, b);
    ID3D12GraphicsCommandList_Close(O.pcl);
    ID3D12CommandList *lists[1] = { (ID3D12CommandList *)O.pcl };
    ID3D12CommandQueue_ExecuteCommandLists(O.q, 1, lists);
    O.pfval[k] = ++O.pnext; ID3D12CommandQueue_Signal(O.q, O.pfence, O.pfval[k]);
    ID3D12Resource_Release(bb);
    /* publish: the VR thread draws from this slot next (same queue, so the GPU runs our copy first) */
    EnterCriticalSection(&O.lk);
    O.srcposeok[slot] = g_present_pose_ok; if (g_present_pose_ok) memcpy(O.srcpose[slot], g_present_pose, sizeof O.srcpose[slot]);
    O.srceye[slot] = g_present_pose_ok ? (int)g_present_eye : -1;   /* v37 */
    {   /* v20: in menus (pause, map: no game frame for 250 ms) the picture is a 60 deg tall screen, held where it was */
        static LONG64 lastcalls; static uint64_t lastnew; uint64_t now = GetTickCount64(); LONG64 c = g_ffx_calls;
        if (c != lastcalls) { lastcalls = c; lastnew = now; }
        int menu = now - lastnew > 250 || g_screen;
        static int wasmenu; if (menu != wasmenu) { logf_("headset output: %s", menu ? (g_screen ? "SCREEN MODE (numpad *): a 60 deg screen" : "menu (no game frames): shown as a 60 deg screen") : "back in the game"); wasmenu = menu; }
        {   /* v34: screen mode holds the screen where you looked when it started (the game's frames keep coming) */
            static float held[12]; static int had;
            if (g_screen) { if (!had && g_head_abs_ok) { for (int i = 0; i < 12; i++) held[i] = g_head_abs[i]; had = 1; }
                if (had) { O.srcposeok[slot] = 1; memcpy(O.srcpose[slot], held, sizeof held); } }
            else had = 0; }
        O.srcvfov[slot] = menu ? 1.0472f : g_game_vfov; O.inmenu = menu; O.srczm[slot] = 1.f;
        /* v27: a zoomed picture (game rendered narrower than the lock) is stretched over the lock's full view */
        float lk = g_lockfov * 0.01745329f;
        if (!menu && g_fovlock && g_vr_live && lk > 0.5f && g_game_vfov > 0.05f && g_game_vfov < lk - 0.01f) {
            O.srczm[slot] = tanf(lk * 0.5f) / tanf(g_game_vfov * 0.5f); O.srcvfov[slot] = lk; }
        O.srcaim[slot] = menu ? 0 : (int)g_aimcam;   /* v51 */
        O.srcasp[slot] = menu ? 0.f : g_scene_asp;   /* v50: 0 = the picture's pixel shape */
        O.srcmenu[slot] = menu;
    }
    O.srcds[slot] = -1;   /* v35: the depth copied for this frame (the newest copy before this present) */
    if (DC.made) { AcquireSRWLockShared(&DC.lk); int l = DC.latest;   /* v52: only a depth copy made for a picture of now (run 50: the last copy, frozen, went on being used) */
        if (l >= 0) { if (GetTickCount64() - DC.capms[l] < 250) { O.srcds[slot] = l; O.srcdgen[slot] = DC.gen[l]; } else InterlockedIncrement64(&DC.stale); }
        ReleaseSRWLockShared(&DC.lk); }
    O.srcui[slot] = -1;   /* v44: the HUD layer copied for this frame: the newest copy whose list has been run (not older than 250 ms) */
    if (UL.made && g_hud) { uint64_t now = GetTickCount64(); AcquireSRWLockShared(&UL.lk); int best = -1;
        for (int i = 0; i < USLOTS; i++) if (UL.sig[i] && !UL.pend[i] && (best < 0 || UL.gen[i] > UL.gen[best])) best = i;
        if (best >= 0 && now - UL.capms[best] < 250) { O.srcui[slot] = best; O.srcugen[slot] = UL.gen[best]; } else if (best >= 0) UL.stale++;
        ReleaseSRWLockShared(&UL.lk); }
    O.srcseq[slot] = ++O.seq; O.srcfv[slot] = O.pfval[k]; O.srcms[slot] = GetTickCount64(); O.latest = slot;
    LeaveCriticalSection(&O.lk);
    O.copies++;
}
static void rotvec3(const float *R, float *v) {   /* rotation matrix (row-major 3x3) -> axis * angle */
    float tr = R[0] + R[4] + R[8], c = (tr - 1.f) * 0.5f; if (c > 1.f) c = 1.f; if (c < -1.f) c = -1.f;
    float a = acosf(c), s = sinf(a), k = a < 1e-4f ? 0.5f : a / (2.f * s);
    v[0] = (R[7] - R[5]) * k; v[1] = (R[2] - R[6]) * k; v[2] = (R[3] - R[1]) * k;
}
static int now_age_ok(uint64_t pubms) { return pubms && GetTickCount64() - pubms < 80; }
/* v68: the hand markers, drawn into both eye pictures after the game picture. For each tracked Sense controller: a ball
   at the controller's own origin, a line of dots along its -Z (where SteamVR says it points; left blue, right orange)
   out to 2 m, and two white dots along its +Y. Each dot is placed for each eye from its real position, so the dots sit
   in depth. HM = the head pose the picture is handed to SteamVR with; poses = this refresh's device poses */
static void hm_draw(ID3D12GraphicsCommandList *cl, D3D12_CPU_DESCRIPTOR_HANDLE crtv, int set, const float *HM, const ovr_pose_t *poses, const D3D12_RECT *full) {
    static int lastv[2] = { -1, -1 };
    int any = 0;
    for (int h = 0; h < 2; h++) { LONG ix = g_hand_idx[h]; int v = HM && ix > 0 && ix < 64 && poses[ix].valid;
        if (v != lastv[h]) { lastv[h] = v; logf_("hand markers: %s controller %s", h ? "right" : "left", v ? "tracked: drawn" : "not tracked (or not known to SteamVR): not drawn"); }
        any |= v; }
    if (!any) return;
    ID3D12GraphicsCommandList_SetPipelineState(cl, g_hm_pso);
    for (int e = 0; e < 2; e++) {
        D3D12_CPU_DESCRIPTOR_HANDLE r = crtv; r.ptr += (SIZE_T)(set * 2 + e) * O.rtvinc;
        ID3D12GraphicsCommandList_OMSetRenderTargets(cl, 1, &r, FALSE, 0);
        float sx = (float)O.ew / (O.R[e] - O.L[e]), sy = (float)O.eh / (O.B[e] - O.T[e]);
        for (int h = 0; h < 2; h++) { LONG ix = g_hand_idx[h]; if (!(ix > 0 && ix < 64 && poses[ix].valid)) continue;
            const float *G = &poses[ix].m[0][0];
            float o[3] = { G[3], G[7], G[11] }, f[3] = { -G[2], -G[6], -G[10] }, u[3] = { G[1], G[5], G[9] };
            for (int k = 0; k < 14; k++) {
                float d = 0.f, rad = 0.015f, col[3] = { h ? 1.f : 0.1f, h ? 0.55f : 0.8f, h ? 0.1f : 1.f }; const float *dir = f;
                if (k >= 1 && k <= 11) { d = 0.05f * powf(1.45f, (float)(k - 1)); rad = 0.006f; }
                else if (k >= 12) { d = 0.03f * (float)(k - 11); rad = 0.005f; dir = u; col[0] = col[1] = col[2] = 1.f; }
                float w[3] = { o[0] + dir[0] * d - HM[3], o[1] + dir[1] * d - HM[7], o[2] + dir[2] * d - HM[11] };
                float px = HM[0]*w[0] + HM[4]*w[1] + HM[8]*w[2] - g_eye_off[e][0];      /* head space: x right, y up, z back */
                float py = HM[1]*w[0] + HM[5]*w[1] + HM[9]*w[2] - g_eye_off[e][1];
                float pz = HM[2]*w[0] + HM[6]*w[1] + HM[10]*w[2] - g_eye_off[e][2];
                if (pz > -0.04f) continue;                                               /* behind the eye or touching it */
                float cx = (px / -pz - O.L[e]) * sx, cy = (-py / -pz - O.T[e]) * sy, rp = rad / -pz * sx;
                if (rp < 2.5f) rp = 2.5f; if (rp > 200.f) rp = 200.f;
                D3D12_RECT sc = { (LONG)floorf(cx - rp - 1.f), (LONG)floorf(cy - rp - 1.f), (LONG)ceilf(cx + rp + 1.f), (LONG)ceilf(cy + rp + 1.f) };
                if (sc.left < 0) sc.left = 0; if (sc.top < 0) sc.top = 0; if (sc.right > (LONG)O.ew) sc.right = (LONG)O.ew; if (sc.bottom > (LONG)O.eh) sc.bottom = (LONG)O.eh;
                if (sc.right <= sc.left || sc.bottom <= sc.top) continue;
                float c[32]; memset(c, 0, sizeof c); c[0] = cx; c[1] = cy; c[2] = rp; c[3] = rp > 5.f ? 1.5f : 0.8f; c[4] = col[0]; c[5] = col[1]; c[6] = col[2];
                ID3D12GraphicsCommandList_RSSetScissorRects(cl, 1, &sc);
                ID3D12GraphicsCommandList_SetGraphicsRoot32BitConstants(cl, 0, 32, c, 0);
                ID3D12GraphicsCommandList_DrawInstanced(cl, 3, 1, 0, 0);
            } }
    }
    ID3D12GraphicsCommandList_RSSetScissorRects(cl, 1, full);
    ID3D12GraphicsCommandList_SetPipelineState(cl, O.pso);
    InterlockedIncrement64(&g_hm_draws);
}
static void reaim_mat(const float *F, const float *H, float *M) {   /* M = F^T H (3x3 in a 3x4) */
    for (int i = 0; i < 12; i++) M[i] = 0.f;
    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) M[r * 4 + c] = F[0 * 4 + r] * H[0 * 4 + c] + F[1 * 4 + r] * H[1 * 4 + c] + F[2 * 4 + r] * H[2 * 4 + c];
}
static DWORD WINAPI vr_thread(LPVOID unused) {
    (void)unused;
    typedef int32_t (*submit_t)(int32_t eye, void *tex, vrtb_t *bounds, int32_t flags);
    typedef int32_t (*wait_t)(void *render, uint32_t n, void *game, uint32_t gn);
    LONG64 lastseq = 0; int cur = -1, set = 0; float pose[12]; int poseok = 0; UINT64 needfv = 0; float fvfov = 0.8648f, fzm = 1.f, fasp = 0.f; int faim = 0;
    int curj = -1, subpose_h = 0, curposeok = 0, curst = 0, curui = 0, curlined = 0, curwant = 0, curmid = 0; uint64_t hudms = 0; float subH[12], curpose[12];   /* v44 curui: the current picture has its HUD taken out (O.cln, O.hud) */   /* curst: the 3D eye pictures hold the current picture */
    /* v37 AER: each eye's held picture (O.st[e]) and the head pose it was drawn for */
    int aerhave[2] = { 0, 0 }, aerlast = -1, aermiss = 0, subaer = 0; float aerpose[2][12], subpe[2][12];
    memset(aerpose, 0, sizeof aerpose); memset(subpe, 0, sizeof subpe);
    D3D12_GPU_DESCRIPTOR_HANDLE gsrv; gsrv = ID3D12DescriptorHeap_GetGPUDescriptorHandleForHeapStart(O.srvh);
    D3D12_CPU_DESCRIPTOR_HANDLE crtv; crtv = ID3D12DescriptorHeap_GetCPUDescriptorHandleForHeapStart(O.rtvh);
    for (;;) {
        g_vr_idle = 0; MemoryBarrier();
        if (!g_out_on || O.failed || !g_vr_live || !g_vrcomp) { g_vr_idle = 1; cur = -1; curj = -1; curposeok = 0; subpose_h = 0; curst = 0; curui = 0; hudms = 0; aerhave[0] = aerhave[1] = 0; aerlast = -1; subaer = 0; Sleep(50); continue; }
        ovr_pose_t poses[64];   /* v68: every device, for the hand markers */
        uint64_t wt0 = GetTickCount64();
        int32_t we = ((wait_t)g_vrcomp[2])(poses, 64, 0, 0);      /* SteamVR's pacing, on this thread only */
        if (we) { O.waiterr++; static int lastwe; if (we != lastwe) { logf_("headset output: SteamVR wait error %d (SteamVR busy or closed?)", we); lastwe = we; } Sleep(20); }
        {   /* SteamVR gone? its wait fails, or returns at once, for 5 s straight */
            static uint64_t bad_since; static int fast; uint64_t now = GetTickCount64();
            fast = (now - wt0 < 1) ? fast + 1 : 0;
            int bad = we != 0 || fast > 50;
            if (!bad) bad_since = 0; else if (!bad_since) bad_since = now;
            else if (now - bad_since > 5000 && !g_vr_restart) { logf_("headset output: SteamVR stopped pacing us for 5 s: reconnecting"); g_vr_restart = 1; bad_since = 0; }
        }
        int j = -1; float np[12]; int npok = 0, isnew = 0, nds = -1, nmenu = 0, ney = -1, nui = -1; LONG64 ndgen = 0, nugen = 0;
        /* v22 edge fill: the newest head pose SteamVR gave for this refresh */
        int hok = !we && poses[0].valid && g_edgefill; float H[12]; if (hok) memcpy(H, poses[0].m, sizeof H);
        EnterCriticalSection(&O.lk);
        if (O.latest >= 0 && O.srcseq[O.latest] != lastseq) {
            j = O.latest; O.vrusing = j; lastseq = O.srcseq[j]; needfv = O.srcfv[j]; if (O.srcvfov[j] > 0.1f && O.srcvfov[j] < 2.4f) { fvfov = O.srcvfov[j]; fzm = O.srczm[j]; fasp = O.srcasp[j]; faim = O.srcaim[j]; } npok = O.srcposeok[j]; if (npok) memcpy(np, O.srcpose[j], sizeof np);
            curj = j; isnew = 1; curposeok = npok; if (npok) memcpy(curpose, np, sizeof curpose); nds = O.srcds[j]; ndgen = O.srcdgen[j]; nmenu = O.srcmenu[j]; ney = O.srceye[j]; nui = O.srcui[j]; nugen = O.srcugen[j]; }
        else if (hok && curposeok && cur >= 0 && curj >= 0 && O.srcseq[curj] == lastseq) {
            j = curj; O.vrusing = j; npok = 1; memcpy(np, curpose, sizeof np); }   /* same picture, re-aimed to the newer head pose */
        uint64_t pubms = j >= 0 ? O.srcms[j] : 0;
        LeaveCriticalSection(&O.lk);
        float djx = 0.f, djy = 0.f;   /* v65: the jitter of the depth copy this picture is drawn from */
        int stnow = 0; UINT64 dfv = 0; float dnear = 0.1f, dfar = 10000.f;   /* v35: draw this new picture in 3D? (its depth copied and run) */
        /* v37 AER: a new picture drawn from one eye's position goes into that eye's held picture; the other eye keeps its
           own. A picture without an eye is skipped (three in a row: back to one picture for both eyes); menus and zoom
           are one picture for both eyes */
        int aer = g_st_mode == 3 && O.stok, aercopy = -1;
        if (!aer) { aerhave[0] = aerhave[1] = 0; aerlast = -1; aermiss = 0; }
        else if (isnew) {
            if (nmenu || fzm > 1.01f || !npok) { aerhave[0] = aerhave[1] = 0; aerlast = -1; aermiss = 0; O.aermono++; }
            else if (ney < 0 || ney > 1) { O.aernoeye++; if (++aermiss >= 3) { aerhave[0] = aerhave[1] = 0; aerlast = -1; } }
            else { aercopy = ney; aermiss = 0; } }
        if (isnew && st_depth_mode() && O.psost && DC.ready) {
            if (nds >= 0 && !nmenu && fzm < 1.01f) { AcquireSRWLockExclusive(&DC.lk);
                if (DC.gen[nds] == ndgen && DC.sig[nds]) { stnow = 1; dfv = DC.sig[nds]; dnear = DC.nearp[nds]; dfar = DC.farp[nds]; djx = DC.jx[nds]; djy = DC.jy[nds]; DC.vrusing = nds; } else DC.notready++;
                ReleaseSRWLockExclusive(&DC.lk); }
            else if (!nmenu && fzm < 1.01f) DC.nodepth++; }
        /* v44: take the HUD out of this new picture? (its HUD copy has been run; not in menus, screen mode or zoom: those stay one flat picture) */
        int uinow = 0, linednow = 0; UINT64 ufv = 0;
        if (isnew && g_hud && O.hudok && !nmenu && fzm < 1.01f) {
            if (nui >= 0) { AcquireSRWLockExclusive(&UL.lk);
                if (UL.gen[nui] == nugen && UL.sig[nui]) { uinow = 1; ufv = UL.sig[nui]; UL.vrusing = nui; } else UL.notready++;
                ReleaseSRWLockExclusive(&UL.lk); }
            else UL.none++;
            /* no copy for this picture: the HUD of the picture before (still in O.hud) is close enough, and far better than the HUD jumping back for a frame */
            if (!uinow && hudms && GetTickCount64() - hudms < 300) { uinow = 2; UL.reused++; } }
        float M[12] = { 1, 0, 0, 0,  0, 1, 0, 0,  0, 0, 1, 0 }; int reaim = 0;
        if (j >= 0 && hok && npok) {   /* M = F^T H: a direction in the newest head pose -> the same direction in the frame's head pose */
            for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) M[r * 4 + c] = np[0 * 4 + r] * H[0 * 4 + c] + np[1 * 4 + r] * H[1 * 4 + c] + np[2 * 4 + r] * H[2 * 4 + c];
            reaim = 1;
            float tr = M[0] + M[5] + M[10], ca = (tr - 1.f) * 0.5f; if (ca > 1.f) ca = 1.f; if (ca < -1.f) ca = -1.f;
            float ang = acosf(ca) * 57.29578f; O.reaims++; O.aimsum += ang; if (ang > O.aimmax) O.aimmax = ang;
            {   /* v23: learn the prediction: the leftover turn (F to H, in tracking space) along the head's turn direction,
                   divided by its speed, is how far ahead the prediction still falls short (or overshoots) */
                static float Hp[12]; static LONG64 tq0, fq; LARGE_INTEGER q; QueryPerformanceCounter(&q);
                if (!fq) { LARGE_INTEGER x; QueryPerformanceFrequency(&x); fq = x.QuadPart; }
                double dt = tq0 ? (double)(q.QuadPart - tq0) / (double)fq : 0.0;
                if (dt > 0.004 && dt < 0.05 && !O.inmenu && fzm < 1.01f && now_age_ok(pubms)) {
                    float W[9], V[9];   /* W = H F^T (world, F to H); V = H Hp^T (world, last refresh to this) */
                    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) {
                        W[r * 3 + c] = H[r * 4 + 0] * np[c * 4 + 0] + H[r * 4 + 1] * np[c * 4 + 1] + H[r * 4 + 2] * np[c * 4 + 2];
                        V[r * 3 + c] = H[r * 4 + 0] * Hp[c * 4 + 0] + H[r * 4 + 1] * Hp[c * 4 + 1] + H[r * 4 + 2] * Hp[c * 4 + 2]; }
                    float rw[3], rv[3]; rotvec3(W, rw); rotvec3(V, rv);
                    float w2 = (rv[0]*rv[0] + rv[1]*rv[1] + rv[2]*rv[2]) / (float)(dt * dt);   /* (rad/s)^2 */
                    float wn = sqrtf(w2), rwn = sqrtf(rw[0]*rw[0] + rw[1]*rw[1] + rw[2]*rw[2]);
                    if (wn > 0.7f && wn < 10.f && rwn < 0.35f) {
                        float res = (rw[0]*rv[0] + rw[1]*rv[1] + rw[2]*rv[2]) / (float)dt / w2;   /* seconds still to predict */
                        if (res > -0.05f && res < 0.1f) { float pp = g_pred_s + 0.02f * res; if (pp < 0.f) pp = 0.f; if (pp > 0.090f) pp = 0.090f;
                            if (g_pred_on) g_pred_s = pp; O.predn++; O.predres += res; }
                    }
                }
                memcpy(Hp, H, sizeof Hp); tq0 = q.QuadPart;
            }
            if (fzm > 1.01f) {   /* v27: zoomed: the picture is magnified, so the head's turn since it was drawn moves it by
                                    the same magnification (like binoculars): scale the re-aim rotation's angle */
                float R[9], v[3]; for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) R[r * 3 + c] = M[r * 4 + c];
                rotvec3(R, v); float a = sqrtf(v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
                if (a > 1e-6f) { float x = v[0] / a, y = v[1] / a, z = v[2] / a, b = a * fzm; if (b > 1.5f) b = 1.5f;
                    float cb = cosf(b), sb = sinf(b), t = 1.f - cb;
                    M[0] = t*x*x + cb;   M[1] = t*x*y - sb*z; M[2] = t*x*z + sb*y;
                    M[4] = t*x*y + sb*z; M[5] = t*y*y + cb;   M[6] = t*y*z - sb*x;
                    M[8] = t*x*z - sb*y; M[9] = t*y*z + sb*x; M[10] = t*z*z + cb; }
            }
            if (ang > 12.f && fzm < 1.01f) { O.bigaim++; static uint64_t lt; uint64_t now = GetTickCount64();
                if (now - lt > 250) { lt = now; logf_("hitch log: head %.1f deg from where the picture was drawn (picture %llu ms old%s)", ang, (unsigned long long)(now - pubms), isnew ? ", new" : ""); } }
        }
        if (j >= 0) {   /* a new game picture, or (edge fill) the same one re-aimed: draw it into the next set of eye images */
            int k = O.vframe++ % 3;
            if (O.vfval[k] && ID3D12Fence_GetCompletedValue(O.vfence) < O.vfval[k]) { ID3D12Fence_SetEventOnCompletion(O.vfence, O.vfval[k], O.vev); WaitForSingleObject(O.vev, 2000); }
            if (O.vfval[k] && ID3D12Fence_GetCompletedValue(O.vfence) < O.vfval[k]) { O.vframe--; EnterCriticalSection(&O.lk); O.vrusing = -1; LeaveCriticalSection(&O.lk);
                if (stnow) { AcquireSRWLockExclusive(&DC.lk); DC.vrusing = -1; ReleaseSRWLockExclusive(&DC.lk); }
                if (uinow == 1) { AcquireSRWLockExclusive(&UL.lk); UL.vrusing = -1; ReleaseSRWLockExclusive(&UL.lk); }
                if (isnew) { curst = 0; curui = 0; } goto submit; }
            set = cur < 0 ? 0 : (cur + 1) % 3;
            if (O.tsmap && O.tsok[k]) { UINT64 t0 = O.tsmap[k * 2], t1 = O.tsmap[k * 2 + 1];   /* v36: this list's last run is done */
                if (t1 > t0) { O.stms += (double)(t1 - t0) * 1000.0 / (double)O.tsfreq; O.stn++; } O.tsok[k] = 0; }
            ID3D12CommandAllocator_Reset(O.valloc[k]);
            ID3D12GraphicsCommandList *cl = O.vcl;
            ID3D12GraphicsCommandList_Reset(cl, O.valloc[k], O.pso);
            D3D12_RESOURCE_BARRIER b[2]; memset(b, 0, sizeof b);
            for (int e = 0; e < 2; e++) { b[e].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; b[e].Transition.pResource = O.eye[set][e]; b[e].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
                b[e].Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; b[e].Transition.StateAfter = D3D12_RESOURCE_STATE_RENDER_TARGET; }
            ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, b);
            ID3D12GraphicsCommandList_SetGraphicsRootSignature(cl, O.rs);
            ID3D12DescriptorHeap *heaps[1] = { O.srvh }; ID3D12GraphicsCommandList_SetDescriptorHeaps(cl, 1, heaps);
            D3D12_GPU_DESCRIPTOR_HANDLE g = gsrv; g.ptr += (UINT64)j * O.srvinc;
            ID3D12GraphicsCommandList_SetGraphicsRootDescriptorTable(cl, 1, g);
            { D3D12_GPU_DESCRIPTOR_HANDLE gd = gsrv; gd.ptr += (UINT64)(3 + (stnow ? nds : 0)) * O.srvinc; ID3D12GraphicsCommandList_SetGraphicsRootDescriptorTable(cl, 2, gd); }
            ID3D12GraphicsCommandList_IASetPrimitiveTopology(cl, D3D_PRIMITIVE_TOPOLOGY_TRIANGLELIST);
            if (uinow) {   /* v44: the scene without the HUD into O.cln (everything after this reads it in place of the game picture), and the HUD copy kept in O.hud for the eye pass */
                D3D12_RESOURCE_BARRIER ub[2]; memset(ub, 0, sizeof ub);
                ub[0].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; ub[0].Transition.pResource = O.cln; ub[0].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
                ub[0].Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; ub[0].Transition.StateAfter = D3D12_RESOURCE_STATE_RENDER_TARGET;
                ub[1].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; ub[1].Transition.pResource = O.hud; ub[1].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
                ub[1].Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; ub[1].Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_DEST;
                int nb = uinow == 1 ? 2 : 1;   /* 2 = the HUD already in O.hud is used: no copy */
                ID3D12GraphicsCommandList_ResourceBarrier(cl, nb, ub);
                ID3D12GraphicsCommandList_SetPipelineState(cl, O.psoc);
                D3D12_VIEWPORT pv = { 0, 0, (float)O.bw, (float)O.bh, 0, 1 }; D3D12_RECT pr = { 0, 0, (LONG)O.bw, (LONG)O.bh };
                ID3D12GraphicsCommandList_RSSetViewports(cl, 1, &pv); ID3D12GraphicsCommandList_RSSetScissorRects(cl, 1, &pr);
                D3D12_CPU_DESCRIPTOR_HANDLE r = crtv; r.ptr += (SIZE_T)8 * O.rtvinc;
                ID3D12GraphicsCommandList_OMSetRenderTargets(cl, 1, &r, FALSE, 0);
                { D3D12_GPU_DESCRIPTOR_HANDLE gu = gsrv; gu.ptr += (UINT64)(uinow == 1 ? 9 + nui : 14) * O.srvinc; ID3D12GraphicsCommandList_SetGraphicsRootDescriptorTable(cl, 3, gu); }
                float c[32]; memset(c, 0, sizeof c); c[20] = 1.f / (float)O.bw; c[21] = 1.f / (float)O.bh;
                linednow = g_hud % 7 == 6;   /* v61: the HUD is taken out everywhere again; the middle is drawn back by the 3D pass (v60 left it in the scene: icons looked painted on) */
                ID3D12GraphicsCommandList_SetGraphicsRoot32BitConstants(cl, 0, 32, c, 0);
                ID3D12GraphicsCommandList_DrawInstanced(cl, 3, 1, 0, 0);
                if (uinow == 1) { D3D12_TEXTURE_COPY_LOCATION cd, cs; memset(&cd, 0, sizeof cd); memset(&cs, 0, sizeof cs);
                    cd.pResource = O.hud; cd.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
                    cs.pResource = UL.slot[nui]; cs.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
                    ID3D12GraphicsCommandList_CopyTextureRegion(cl, &cd, 0, 0, 0, &cs, 0); hudms = GetTickCount64(); }
                for (int i = 0; i < 2; i++) { D3D12_RESOURCE_STATES t = ub[i].Transition.StateBefore; ub[i].Transition.StateBefore = ub[i].Transition.StateAfter; ub[i].Transition.StateAfter = t; }
                ID3D12GraphicsCommandList_ResourceBarrier(cl, nb, ub);
                ID3D12GraphicsCommandList_SetPipelineState(cl, O.pso);
            }
            if (isnew) { curui = uinow != 0; if (uinow) { curwant = linednow;
                if (g_hudmenu && GetTickCount64() - O.hdms > 2000) g_hudmenu = 0;   /* v63: no small map for 2 s (no 3D pass): back to the usual split */
                curlined = linednow && !g_hudmenu; if (linednow && g_hudmenu) InterlockedIncrement64(&g_hudmenu_pics); } }
            int pic = curui ? 13 : j;   /* the picture everything below reads: the scene without the HUD, or the game picture as it is */
            { D3D12_GPU_DESCRIPTOR_HANDLE gp = gsrv; gp.ptr += (UINT64)pic * O.srvinc; ID3D12GraphicsCommandList_SetGraphicsRootDescriptorTable(cl, 1, gp);
              D3D12_GPU_DESCRIPTOR_HANDLE gh = gsrv; gh.ptr += (UINT64)14 * O.srvinc; ID3D12GraphicsCommandList_SetGraphicsRootDescriptorTable(cl, 3, gh); }
            if (isnew && !stnow) g_dom_sh = 0.f;
            if (stnow) {   /* v35: the two eyes' pictures from their own positions, at the game picture's size */
                {   /* v51 (the tester, run 49: aiming down the sights each eye saw the weapon pushed aside with its smear in the middle):
                       the game draws the sights lined up for ONE camera in the middle of the head. While aiming on foot that camera
                       becomes the aiming eye: it sees the game's own picture untouched, the other eye carries the whole shift */
                    static float w; static uint64_t lt; uint64_t tn = GetTickCount64(); float dt = lt ? (float)(tn - lt) / 1000.f : 0.f; lt = tn; if (dt > 0.1f) dt = 0.1f;
                    LONG de = g_domeye; w += (faim && de ? dt : -dt) / 0.25f; if (w > 1.f) w = 1.f; if (w < 0.f) w = 0.f;
                    g_dom_sh = de ? g_eye_off[de == 2 ? 0 : 1][0] * (w * w * (3.f - 2.f * w)) : 0.f; if (w > 0.f && de) InterlockedIncrement64(&g_dom_n); }
                if (O.tsmap) ID3D12GraphicsCommandList_EndQuery(cl, O.tsq, D3D12_QUERY_TYPE_TIMESTAMP, k * 2);
                D3D12_RESOURCE_BARRIER sb[2]; memset(sb, 0, sizeof sb);
                for (int e = 0; e < 2; e++) { sb[e].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; sb[e].Transition.pResource = O.st[e]; sb[e].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
                    sb[e].Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; sb[e].Transition.StateAfter = D3D12_RESOURCE_STATE_RENDER_TARGET; }
                ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, sb);
                ID3D12GraphicsCommandList_SetPipelineState(cl, O.psost);
                D3D12_VIEWPORT pv = { 0, 0, (float)O.bw, (float)O.bh, 0, 1 }; D3D12_RECT pr = { 0, 0, (LONG)O.bw, (LONG)O.bh };
                ID3D12GraphicsCommandList_RSSetViewports(cl, 1, &pv); ID3D12GraphicsCommandList_RSSetScissorRects(cl, 1, &pr);
                float pasp = fasp > 1.05f && fasp < 1.70f ? fasp : (float)O.bw / (float)O.bh; float tvp = tanf(fvfov * 0.5f), thp = tvp * pasp, str = g_st_strs[g_st_str % 6];
                float wmax = 1.f / (dnear > 0.01f ? dnear : 0.01f); if (wmax > 10.f) wmax = 10.f;
                float A = 1.f / dnear - 1.f / dfar, B = 1.f / dfar;
                int mapnow = curui && curwant && O.psohd && O.hd, midnow = mapnow && curlined; float midcap = wmax < 2.5f ? wmax : 2.5f;   /* v61: a HUD piece is never put nearer than 40 cm */   /* v63: the small map is made while the lined-up HUD is chosen, also while a menu is up (to see it close) */
                if (mapnow) {   /* the small map: per 8x8 block of the HUD layer, its alpha and the nearness of the scene behind it */
                    D3D12_RESOURCE_BARRIER hb; memset(&hb, 0, sizeof hb); hb.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; hb.Transition.pResource = O.hd; hb.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
                    hb.Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; hb.Transition.StateAfter = D3D12_RESOURCE_STATE_RENDER_TARGET;
                    ID3D12GraphicsCommandList_ResourceBarrier(cl, 1, &hb);
                    ID3D12GraphicsCommandList_SetPipelineState(cl, O.psohd);
                    D3D12_VIEWPORT hv = { 0, 0, (float)O.hdw, (float)O.hdh, 0, 1 }; D3D12_RECT hsr = { 0, 0, (LONG)O.hdw, (LONG)O.hdh };
                    ID3D12GraphicsCommandList_RSSetViewports(cl, 1, &hv); ID3D12GraphicsCommandList_RSSetScissorRects(cl, 1, &hsr);
                    D3D12_CPU_DESCRIPTOR_HANDLE r = crtv; r.ptr += (SIZE_T)9 * O.rtvinc;
                    ID3D12GraphicsCommandList_OMSetRenderTargets(cl, 1, &r, FALSE, 0);
                    float c[32]; memset(c, 0, sizeof c);
                    c[4] = 1.f / (float)O.bw; c[5] = 1.f / (float)O.bh; c[26] = A; c[27] = B; c[31] = midcap;
                    ID3D12GraphicsCommandList_SetGraphicsRoot32BitConstants(cl, 0, 32, c, 0);
                    ID3D12GraphicsCommandList_DrawInstanced(cl, 3, 1, 0, 0);
                    if (O.hdmap[0]) {   /* v63: the map into a read-back buffer; the one filled a picture ago is read here */
                        int wi = (int)(O.hdn & 1);
                        if (O.hdn >= 2) { const unsigned char *mp = O.hdmap[wi]; double sum = 0; unsigned cnt = 0;   /* this buffer was filled two pictures ago, and is filled again only when this list runs */
                            for (UINT y2 = 1; y2 < O.hdh; y2 += 2) { const unsigned short *row = (const unsigned short *)(mp + (size_t)y2 * O.hdrp);
                                for (UINT x2 = 1; x2 < O.hdw; x2 += 2) { float a = half_f(row[x2 * 4 + 1]); if (a > 16.f) a = 16.f; if (a > 0.f) sum += a; cnt++; } }
                            float avg = cnt ? (float)(sum / 16.0 / cnt) : 0.f; g_hudmenu_a = avg;
                            if (!g_hudmenu && avg >= 0.5f) { g_hudmenu = 1; InterlockedIncrement64(&g_hudmenu_n); }
                            else if (g_hudmenu && avg < 0.35f) g_hudmenu = 0; }
                        hb.Transition.StateBefore = D3D12_RESOURCE_STATE_RENDER_TARGET; hb.Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_SOURCE;
                        ID3D12GraphicsCommandList_ResourceBarrier(cl, 1, &hb);
                        D3D12_TEXTURE_COPY_LOCATION cd, cs; memset(&cd, 0, sizeof cd); memset(&cs, 0, sizeof cs);
                        cd.pResource = O.hdrb[wi]; cd.Type = D3D12_TEXTURE_COPY_TYPE_PLACED_FOOTPRINT;
                        cd.PlacedFootprint.Footprint.Format = DXGI_FORMAT_R16G16B16A16_FLOAT; cd.PlacedFootprint.Footprint.Width = O.hdw; cd.PlacedFootprint.Footprint.Height = O.hdh; cd.PlacedFootprint.Footprint.Depth = 1; cd.PlacedFootprint.Footprint.RowPitch = O.hdrp;
                        cs.pResource = O.hd; cs.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
                        ID3D12GraphicsCommandList_CopyTextureRegion(cl, &cd, 0, 0, 0, &cs, 0);
                        O.hdn++; O.hdms = GetTickCount64();
                        hb.Transition.StateBefore = D3D12_RESOURCE_STATE_COPY_SOURCE; hb.Transition.StateAfter = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; }
                    else { hb.Transition.StateBefore = D3D12_RESOURCE_STATE_RENDER_TARGET; hb.Transition.StateAfter = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; }
                    ID3D12GraphicsCommandList_ResourceBarrier(cl, 1, &hb);
                    ID3D12GraphicsCommandList_SetPipelineState(cl, O.psost);
                    ID3D12GraphicsCommandList_RSSetViewports(cl, 1, &pv); ID3D12GraphicsCommandList_RSSetScissorRects(cl, 1, &pr);
                    if (midnow) InterlockedIncrement64(&g_mid_n); }
                if (isnew) curmid = midnow;
                for (int e = 0; e < 2; e++) {
                    float ox = (g_eye_off[e][0] - g_dom_sh) * str, oy = g_eye_off[e][1] * str, oz = g_eye_off[e][2] * str;
                    float rngtx = wmax * fabsf(ox) / (2.f * thp) * (float)DC.w;   /* longest search, depth texels */
                    float nst = ceilf(rngtx / 3.f); if (nst < 8.f) nst = 8.f; if (nst > 40.f) nst = 40.f;
                    D3D12_CPU_DESCRIPTOR_HANDLE r = crtv; r.ptr += (SIZE_T)(6 + e) * O.rtvinc;
                    ID3D12GraphicsCommandList_OMSetRenderTargets(cl, 1, &r, FALSE, 0);
                    float c[32]; memset(c, 0, sizeof c);
                    c[4] = 1.f / (float)DC.w; c[5] = 1.f / (float)DC.h; c[6] = nst; c[7] = (float)g_st_mode; c[24] = thp; c[25] = tvp; c[26] = A; c[27] = B; c[28] = ox; c[29] = oy; c[30] = oz; c[31] = wmax;
                    if (g_fill) { c[20] = 1.f; c[21] = 0.02f; c[22] = djx / (float)DC.w; c[23] = djy / (float)DC.h; InterlockedIncrement64(&g_fill_n); }   /* v65: sh = new fill on, edge test, where this depth copy's samples really sit */
                    if (midnow) {   /* v61: the HUD's middle: each piece flat, at the nearness of what is behind it (from the small map) */
                        float kx = (fabsf(ox) + fabsf(oz) * thp) / (2.f * thp), ky = (fabsf(oy) + fabsf(oz) * tvp) / (2.f * tvp), cap = midcap;
                        if (kx * cap > 7.f / (float)O.hdw) cap = 7.f / (float)O.hdw / kx;   /* a piece never moves further than the box of the small map reaches (7 blocks) */
                        if (ky * cap > 7.f / (float)O.hdh) cap = 7.f / (float)O.hdh / ky;
                        c[8] = hud_midx(pasp); c[9] = g_hud_mid[1]; c[10] = 1.f; c[11] = 1.f; c[12] = (float)O.hdw; c[13] = (float)O.hdh; c[14] = kx * cap + 0.002f; c[15] = ky * cap + 0.002f; c[16] = cap;
                        g_mid_cap = cap; }
                    ID3D12GraphicsCommandList_SetGraphicsRoot32BitConstants(cl, 0, 32, c, 0);
                    ID3D12GraphicsCommandList_DrawInstanced(cl, 3, 1, 0, 0);
                }
                for (int e = 0; e < 2; e++) { sb[e].Transition.StateBefore = D3D12_RESOURCE_STATE_RENDER_TARGET; sb[e].Transition.StateAfter = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; }
                ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, sb);
                ID3D12GraphicsCommandList_SetPipelineState(cl, O.pso);
                if (O.tsmap) { ID3D12GraphicsCommandList_EndQuery(cl, O.tsq, D3D12_QUERY_TYPE_TIMESTAMP, k * 2 + 1);
                    ID3D12GraphicsCommandList_ResolveQueryData(cl, O.tsq, D3D12_QUERY_TYPE_TIMESTAMP, k * 2, 2, O.tsrb, (UINT64)k * 16); O.tsok[k] = 1; }
            }
            if (isnew) curst = stnow;
            int usest = curst && st_depth_mode() && O.psost;
            if (aercopy >= 0) {   /* v37: this picture into its eye's held picture */
                ID3D12Resource *asrc = curui ? O.cln : O.src[j];
                D3D12_RESOURCE_BARRIER ab[2]; memset(ab, 0, sizeof ab);
                ab[0].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; ab[0].Transition.pResource = asrc; ab[0].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
                ab[0].Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; ab[0].Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_SOURCE;
                ab[1].Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION; ab[1].Transition.pResource = O.st[aercopy]; ab[1].Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
                ab[1].Transition.StateBefore = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; ab[1].Transition.StateAfter = D3D12_RESOURCE_STATE_COPY_DEST;
                ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, ab);
                D3D12_TEXTURE_COPY_LOCATION cd, cs; memset(&cd, 0, sizeof cd); memset(&cs, 0, sizeof cs);
                cd.pResource = O.st[aercopy]; cd.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
                cs.pResource = asrc; cs.Type = D3D12_TEXTURE_COPY_TYPE_SUBRESOURCE_INDEX;
                ID3D12GraphicsCommandList_CopyTextureRegion(cl, &cd, 0, 0, 0, &cs, 0);
                for (int i = 0; i < 2; i++) { D3D12_RESOURCE_STATES t = ab[i].Transition.StateBefore; ab[i].Transition.StateBefore = ab[i].Transition.StateAfter; ab[i].Transition.StateAfter = t; }
                ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, ab);
                aerhave[aercopy] = 1; memcpy(aerpose[aercopy], np, sizeof np);
                O.aernew[aercopy]++; if (aercopy == aerlast) O.aertwice++; aerlast = aercopy; }
            int useaer = aer && aerhave[0] && aerhave[1]; float Me[2][12];
            for (int e = 0; e < 2; e++) { if (useaer && hok) reaim_mat(aerpose[e], H, Me[e]); else memcpy(Me[e], M, sizeof M); }
            D3D12_VIEWPORT vp = { 0, 0, (float)O.ew, (float)O.eh, 0, 1 }; D3D12_RECT sr = { 0, 0, (LONG)O.ew, (LONG)O.eh };
            ID3D12GraphicsCommandList_RSSetViewports(cl, 1, &vp); ID3D12GraphicsCommandList_RSSetScissorRects(cl, 1, &sr);
            float pixasp = (float)O.bw / (float)O.bh, sasp = fasp > 1.05f && fasp < 1.70f ? fasp : pixasp; float tv = tanf(fvfov * 0.5f), th = tv * sasp;
            for (int e = 0; e < 2; e++) {
                D3D12_CPU_DESCRIPTOR_HANDLE r = crtv; r.ptr += (SIZE_T)(set * 2 + e) * O.rtvinc;
                ID3D12GraphicsCommandList_OMSetRenderTargets(cl, 1, &r, FALSE, 0);
                { D3D12_GPU_DESCRIPTOR_HANDLE gt = gsrv; gt.ptr += (UINT64)(usest || useaer ? 7 + e : pic) * O.srvinc; ID3D12GraphicsCommandList_SetGraphicsRootDescriptorTable(cl, 1, gt); }
                float c[32] = { O.L[e], O.T[e], O.R[e] - O.L[e], O.B[e] - O.T[e], 1.f / th, 1.f / tv,
                               (O.R[e] - O.L[e]) / (float)O.ew / (2.f * th), (O.B[e] - O.T[e]) / (float)O.eh / (2.f * tv),
                               Me[e][0], Me[e][1], Me[e][2], 0,  Me[e][4], Me[e][5], Me[e][6], 0,  Me[e][8], Me[e][9], Me[e][10], 0,
                               1.f / (float)O.bw, 1.f / (float)O.bh, (float)g_sharp * 0.25f, 0,  0, 0, 0, 0,  0, 0, 0, 0 };
                if (curui) {   /* v44: the HUD layer, flat: shrunk toward the middle to the chosen width, floating g_hud_dist m away (each eye sees it shifted) */
                    LONG hs = g_hud % 7; float wd = hs ? g_hud_wdeg[hs] : -1.f, pl = wd < 0.f ? 1.f : tanf(wd * 0.5f * 0.01745329f) / th; if (pl > 1.f) pl = 1.f; if (pl < 0.1f) pl = 0.1f;
                    c[24] = 1.f / pl; c[25] = (g_eye_off[e][0] - (usest ? g_dom_sh : 0.f)) * g_st_strs[g_st_str % 6] / g_hud_dist / (2.f * th); c[26] = 1.f; c[27] = 1.f;
                    c[28] = wd < 0.f ? 1.f : pixasp / sasp;
                    if (curlined) { c[29] = hud_midx(sasp); c[30] = g_hud_mid[1]; if (!(usest && curmid)) c[31] = 1.f; } }   /* v61: the middle is left out of the small flat HUD: the 3D pass drew it (or, without 3D, it is drawn here at true size) */   /* v50: the HUD keeps its own 16:9 shape when the scene has the headset's */
                ID3D12GraphicsCommandList_SetGraphicsRoot32BitConstants(cl, 0, 32, c, 0);
                ID3D12GraphicsCommandList_DrawInstanced(cl, 3, 1, 0, 0);
            }
            if (g_hm_pso && g_hm_on && g_sense && !we) hm_draw(cl, crtv, set, reaim ? H : (npok ? np : 0), poses, &sr);   /* v68 */
            for (int e = 0; e < 2; e++) { b[e].Transition.StateBefore = D3D12_RESOURCE_STATE_RENDER_TARGET; b[e].Transition.StateAfter = D3D12_RESOURCE_STATE_PIXEL_SHADER_RESOURCE; }
            ID3D12GraphicsCommandList_ResourceBarrier(cl, 2, b);
            ID3D12GraphicsCommandList_Close(cl);
            ID3D12CommandList *lists[1] = { (ID3D12CommandList *)cl };
            ID3D12CommandQueue_Wait(O.vq, O.pfence, needfv);          /* the game queue's copy into this slot first */
            if (stnow) ID3D12CommandQueue_Wait(O.vq, DC.fence, dfv);  /* v35: and the depth copy (already signalled on the game's queue) */
            if (uinow == 1) ID3D12CommandQueue_Wait(O.vq, UL.fence, ufv);  /* v44: and the HUD copy */
            ID3D12CommandQueue_ExecuteCommandLists(O.vq, 1, lists);
            O.vfval[k] = ++O.vnext; ID3D12CommandQueue_Signal(O.vq, O.vfence, O.vfval[k]);
            if (stnow) { AcquireSRWLockExclusive(&DC.lk); DC.rd[nds] = O.vfval[k]; DC.vrusing = -1; DC.stpass++; ReleaseSRWLockExclusive(&DC.lk); }
            if (uinow == 1) { AcquireSRWLockExclusive(&UL.lk); UL.rd[nui] = O.vfval[k]; UL.vrusing = -1; UL.drawn++; ReleaseSRWLockExclusive(&UL.lk); }
            EnterCriticalSection(&O.lk); O.vread[j] = O.vfval[k]; O.vrusing = -1; LeaveCriticalSection(&O.lk);
            cur = set; poseok = npok; if (npok) memcpy(pose, np, sizeof pose);
            subpose_h = reaim; if (reaim) memcpy(subH, H, sizeof subH);
            subaer = useaer && !reaim; if (subaer) memcpy(subpe, aerpose, sizeof subpe);   /* v37: edge fill off: each eye's own pose */
            O.renders++;
        }
    submit:
        if (cur < 0) continue;
        for (int e = 0; e < 2; e++) {
            d3d12tex_t dt = { O.eye[cur][e], O.vq, 0 };
            vrtexpose_t tp; memset(&tp, 0, sizeof tp); tp.handle = &dt; tp.type = 4 /* DirectX12 */; tp.colorspace = 0;
            int flags = 0;
            if (subpose_h) { memcpy(tp.pose, subH, sizeof tp.pose); flags = 0x08; }   /* v22: drawn for this head pose */
            else if (subaer) { memcpy(tp.pose, subpe[e], sizeof tp.pose); flags = 0x08; }
            else if (poseok) { memcpy(tp.pose, pose, sizeof tp.pose); flags = 0x08 /* Submit_TextureWithPose */; }
            int32_t err = ((submit_t)g_vrcomp[5])(e, &tp, 0, flags);
            if (err) { InterlockedIncrement64(&O.errs); if (err != O.lasterr) { logf_("headset output: Submit error %d", err); O.lasterr = err; } }
            else InterlockedIncrement64(&O.submits);
        }
        ((void (*)(void))g_vrcomp[8])();     /* PostPresentHandoff */
    }
    return 0;
}
static void present_stats(void) {   /* how many upscaler dispatches (game frames) between two presents, and on which threads */
    static LONG64 last; LONG64 c = g_ffx_calls, d = c - last; last = c;
    UIP.post = 0;   /* v39 */
    InterlockedIncrement64(&g_ffx_between[d > 3 ? 3 : d]); g_present_tid = GetCurrentThreadId();
    if (d >= 1 && g_ffx_qpc) { static LONG64 f; LARGE_INTEGER q, fq; if (!f) { QueryPerformanceFrequency(&fq); f = fq.QuadPart; } QueryPerformanceCounter(&q);
        g_lag_sum_us += (q.QuadPart - g_ffx_qpc) * 1000000 / f; g_lag_n++; }
}
static HRESULT STDMETHODCALLTYPE hk_present(IDXGISwapChain *sc, UINT sync, UINT flags) {
    if (!t_inpresent && !(flags & DXGI_PRESENT_TEST)) { t_inpresent = 1; present_stats(); out_frame(sc); t_inpresent = 0; }
    t_inpresent++; HRESULT r = g_present_orig(sc, sync, flags); t_inpresent--;
    return r;
}
static HRESULT STDMETHODCALLTYPE hk_present1(IDXGISwapChain1 *sc, UINT sync, UINT flags, const DXGI_PRESENT_PARAMETERS *pp) {
    if (!t_inpresent && !(flags & DXGI_PRESENT_TEST)) { t_inpresent = 1; present_stats(); out_frame((IDXGISwapChain *)sc); t_inpresent = 0; }
    t_inpresent++; HRESULT r = g_present1_orig(sc, sync, flags, pp); t_inpresent--;
    return r;
}
typedef void (STDMETHODCALLTYPE *ecl_t)(ID3D12CommandQueue *q, UINT n, ID3D12CommandList *const *l);
static ecl_t g_ecl_orig;
static ID3D12CommandQueue *g_direct_q[16];
static void STDMETHODCALLTYPE hk_ecl(ID3D12CommandQueue *q, UINT n, ID3D12CommandList *const *l) {
    LONG nd = g_ndirect; int known = 0;
    for (int i = 0; i < nd && i < 16; i++) if (g_direct_q[i] == q) { known = 1; break; }
    if (known) t_lastq = q;
    else if (nd < 16) {
        D3D12_COMMAND_QUEUE_DESC d = ID3D12CommandQueue_GetDesc(q);
        if (d.Type == D3D12_COMMAND_LIST_TYPE_DIRECT) { LONG k = InterlockedIncrement(&g_ndirect) - 1; if (k < 16) g_direct_q[k] = q; t_lastq = q; }
    }
    int hit[DSLOTS], nh = 0;   /* v35: lists carrying a depth copy: signal our fence on this queue right after them */
    if (DC.npend > 0) { AcquireSRWLockExclusive(&DC.lk);
        for (int sl = 0; sl < DSLOTS; sl++) if (DC.pend[sl]) for (UINT i = 0; i < n; i++) if ((void *)l[i] == (void *)DC.pend[sl]) { hit[nh++] = sl; DC.pend[sl] = 0; InterlockedDecrement(&DC.npend); break; }
        ReleaseSRWLockExclusive(&DC.lk); }
    int lh[USLOTS], nlh = 0;   /* v44: lists carrying a HUD layer copy */
    if (UL.npend > 0) { AcquireSRWLockExclusive(&UL.lk);
        for (int sl = 0; sl < USLOTS; sl++) if (UL.pend[sl]) for (UINT i = 0; i < n; i++) if ((void *)l[i] == UL.pend[sl]) { lh[nlh++] = sl; UL.pend[sl] = 0; InterlockedDecrement(&UL.npend); break; }
        ReleaseSRWLockExclusive(&UL.lk); }
    int uh[2], nuh = 0;   /* v39: lists carrying a UI probe copy: signal its fence after them */
    if (UIP.npend > 0) for (int k = 0; k < 2; k++) if (UIP.bstate[k] == 1) for (UINT i = 0; i < n; i++) if ((void *)l[i] == UIP.blist[k]) { uh[nuh++] = k; break; }
    if (UIP.state == 1) { g_ecl_calls++; for (UINT i = 0; i < n && i < 64; i++) if (l[i] && !uip_ours(l[i])) g_ecl_lists++; }
    int rph = 0; if (RP.state == 1) { void *rl = RP.list; for (UINT i = 0; i < n; i++) if ((void *)l[i] == rl) { rph = 1; break; } }   /* v66 */
    g_ecl_orig(q, n, l);
    if (rph) { RP.ms = GetTickCount64(); MemoryBarrier(); InterlockedCompareExchange(&RP.state, 2, 1); }
    if (nuh && UIP.fence) { AcquireSRWLockExclusive(&UIP.lk); UINT64 v = ++UIP.fnext; ID3D12CommandQueue_Signal(q, UIP.fence, v);
        for (int i = 0; i < nuh; i++) if (UIP.bstate[uh[i]] == 1) { UIP.bfv[uh[i]] = v; UIP.bstate[uh[i]] = 2; InterlockedDecrement(&UIP.npend); }
        ReleaseSRWLockExclusive(&UIP.lk); }
    if (nlh && UL.fence) { AcquireSRWLockExclusive(&UL.lk); UINT64 v = ++UL.fnext; ID3D12CommandQueue_Signal(q, UL.fence, v);
        for (int i = 0; i < nlh; i++) UL.sig[lh[i]] = v; UL.sigs++; ReleaseSRWLockExclusive(&UL.lk); }
    if (nh) { AcquireSRWLockExclusive(&DC.lk); UINT64 v = ++DC.fnext; ID3D12CommandQueue_Signal(q, DC.fence, v);
        for (int i = 0; i < nh; i++) DC.sig[hit[i]] = v; DC.sigs++; DC.lastq = q; ReleaseSRWLockExclusive(&DC.lk); }
}
static LRESULT CALLBACK dummy_wndproc(HWND h, UINT m, WPARAM w, LPARAM l) { return DefWindowProcA(h, m, w, l); }
static int install_present_hook(void) {
    HMODULE d3d = LoadLibraryA("d3d12.dll"), dx = LoadLibraryA("dxgi.dll");
    typedef HRESULT (WINAPI *cdev_t)(IUnknown *, D3D_FEATURE_LEVEL, REFIID, void **);
    typedef HRESULT (WINAPI *cfac_t)(UINT, REFIID, void **);
    cdev_t cdev = d3d ? (cdev_t)GetProcAddress(d3d, "D3D12CreateDevice") : 0;
    cfac_t cfac = dx ? (cfac_t)GetProcAddress(dx, "CreateDXGIFactory2") : 0;
    if (!cdev || !cfac) { logf_("headset output: d3d12/dxgi not found"); return 0; }
    ID3D12Device *dev = 0; ID3D12CommandQueue *q = 0; IDXGIFactory2 *fac = 0; IDXGISwapChain1 *sc = 0; int ok = 0;
    WNDCLASSA wc; memset(&wc, 0, sizeof wc); wc.lpfnWndProc = dummy_wndproc; wc.hInstance = GetModuleHandleA(0); wc.lpszClassName = "vrprobe_dummy";
    RegisterClassA(&wc);
    HWND w = CreateWindowA("vrprobe_dummy", "", WS_OVERLAPPEDWINDOW, 0, 0, 64, 64, 0, 0, wc.hInstance, 0);
    if (w && SUCCEEDED(cdev(0, D3D_FEATURE_LEVEL_11_0, &IID_ID3D12Device, (void **)&dev))) {
        D3D12_COMMAND_QUEUE_DESC qd; memset(&qd, 0, sizeof qd); qd.Type = D3D12_COMMAND_LIST_TYPE_DIRECT;
        if (SUCCEEDED(ID3D12Device_CreateCommandQueue(dev, &qd, &IID_ID3D12CommandQueue, (void **)&q)) &&
            SUCCEEDED(cfac(0, &IID_IDXGIFactory2, (void **)&fac))) {
            DXGI_SWAP_CHAIN_DESC1 sd; memset(&sd, 0, sizeof sd);
            sd.Width = 64; sd.Height = 64; sd.Format = DXGI_FORMAT_R8G8B8A8_UNORM; sd.SampleDesc.Count = 1;
            sd.BufferUsage = DXGI_USAGE_RENDER_TARGET_OUTPUT; sd.BufferCount = 2; sd.SwapEffect = DXGI_SWAP_EFFECT_FLIP_DISCARD;
            { void **qv = *(void ***)q; DWORD o2;
              if (VirtualProtect(&qv[10], sizeof(void *), PAGE_READWRITE, &o2)) {
                  g_ecl_orig = (ecl_t)qv[10]; InterlockedExchangePointer(&qv[10], (void *)hk_ecl); VirtualProtect(&qv[10], sizeof(void *), o2, &o2);
                  char a[160]; where(a, sizeof a, (uintptr_t)g_ecl_orig); logf_("headset output: ExecuteCommandLists hooked (%s)", a); } }
            HRESULT hr = IDXGIFactory2_CreateSwapChainForHwnd(fac, (IUnknown *)q, w, &sd, 0, 0, &sc);
            if (SUCCEEDED(hr) && sc) {
                void **vt = *(void ***)sc;
                DWORD old;
                if (VirtualProtect(&vt[8], 15 * sizeof(void *), PAGE_READWRITE, &old)) {
                    g_present_orig = (present_t)vt[8]; g_present1_orig = (present1_t)vt[22];
                    InterlockedExchangePointer(&vt[22], (void *)hk_present1);
                    InterlockedExchangePointer(&vt[8], (void *)hk_present);
                    VirtualProtect(&vt[8], 15 * sizeof(void *), old, &old);
                    char a[160], b[160]; where(a, sizeof a, (uintptr_t)g_present_orig); where(b, sizeof b, (uintptr_t)vt);
                    logf_("headset output: Present hooked (%s, vtable %s)", a, b); ok = 1;
                } else logf_("headset output: could not unprotect the swapchain vtable");
            } else logf_("headset output: throwaway swapchain failed 0x%lx", hr);
        }
    } else logf_("headset output: no D3D12 device for the throwaway swapchain");
    if (sc) IDXGISwapChain1_Release(sc);
    if (fac) IDXGIFactory2_Release(fac);
    if (q) ID3D12CommandQueue_Release(q);
    if (dev) ID3D12Device_Release(dev);
    if (w) DestroyWindow(w);
    return ok;
}

/* put a 5-byte jmp at fn (16-aligned) to hook, with a trampoline running the first `keep` bytes (position-independent) */
static void *install_jmp_hook(const char *name, uint8_t *fn, const uint8_t *want, int keep, void *hook, void *volatile *tramp_out) {
    if (((uintptr_t)fn & 15) || keep < 5 || keep > 16) { logf_("%s: bad hook site", name); return 0; }
    if (memcmp(fn, want, keep) != 0) { dump_bytes(name, fn); logf_("%s: bytes not as expected; not hooked", name); return 0; }
    if (!g_hookpage) g_hookpage = alloc_near(fn);
    if (!g_hookpage || g_hookused + 64 > 4096) { logf_("%s: no memory near the game", name); return 0; }
    uint8_t *pg = g_hookpage + g_hookused; g_hookused += 64;
    pg[0] = 0xff; pg[1] = 0x25; *(uint32_t *)(pg + 2) = 0; *(void **)(pg + 6) = hook;
    memcpy(pg + 32, fn, keep);
    pg[32 + keep] = 0xff; pg[33 + keep] = 0x25; *(uint32_t *)(pg + 34 + keep) = 0; *(void **)(pg + 38 + keep) = (void *)(fn + keep);
    FlushInstructionCache(GetCurrentProcess(), pg, 64);
    int64_t rel = (int64_t)(pg - (fn + 5));
    if (rel > 0x7fffffffLL || rel < -0x7fffffffLL) { logf_("%s: hook memory too far away", name); return 0; }
    uint64_t q; memcpy(&q, fn, 8);
    uint8_t nb[8]; memcpy(nb, fn, 8); nb[0] = 0xe9; *(int32_t *)(nb + 1) = (int32_t)rel;
    uint64_t nq; memcpy(&nq, nb, 8);
    DWORD old;
    if (!VirtualProtect(fn, 8, PAGE_EXECUTE_READWRITE, &old)) { logf_("%s: VirtualProtect failed %lu", name, GetLastError()); return 0; }
    static HANDLE hs[2048]; int nh = 0, done = 0;
    /* v22b: the trampoline must be published BEFORE the jump goes live: the game calls the setter ~40 times a second,
       and run 22 crashed calling a null trampoline in the moment between the patch and the caller's assignment */
    *tramp_out = pg + 32; MemoryBarrier();
    for (int tries = 0; tries < 50 && !done; tries++) {
        if (suspend_all(hs, 2048, &nh, (uintptr_t)fn, (uintptr_t)fn + keep)) {
            InterlockedCompareExchange64((volatile LONG64 *)fn, (LONG64)nq, (LONG64)q);
            done = 1;
        }
        resume_all(hs, nh);
        if (!done) Sleep(1);
    }
    VirtualProtect(fn, 8, old, &old);
    FlushInstructionCache(GetCurrentProcess(), fn, 8);
    if (!done) { *tramp_out = 0; logf_("%s: no safe moment to hook", name); return 0; }
    logf_("%s hooked at game +0x%llx", name, (unsigned long long)(fn - g_base));
    return pg + 32;
}
/* v29: which camera runs this look input. The look function (+0xe4e3d0) has two callers in the game: camera type A
   (update +0x3220c70, returns to +0x3220cd8) and B (update +0x420a0e0, returns to +0x420a147). LarpCity hooks the
   look function's entry, so the return address next to its frame is LarpCity's (run 28: every call "other"); the
   game caller's return address is further up the stack: search for it (once per look helper, then remembered). */
static int look_class(const float *h, const uint64_t *sp) {   /* searched on every call (camera objects come and go) */
    uint64_t ra = (uint64_t)(uintptr_t)g_base + 0x3220cd8, rb = (uint64_t)(uintptr_t)g_base + 0x420a147;
    NT_TIB *tib = (NT_TIB *)NtCurrentTeb(); const uint64_t *top = (const uint64_t *)tib->StackBase;
    int c = 2, at = -1;
    for (int i = 0; i < 0x200 && sp + i < top; i++) { if (sp[i] == ra) { c = 0; at = i; break; } if (sp[i] == rb) { c = 1; at = i; break; } }
    static int logged[3];
    if (!logged[c]) { logged[c] = 1; logf_("look input: first call from camera type %s (helper %p, game caller found %d bytes up the stack; return address at the look function %p)",
                                           c == 0 ? "A" : c == 1 ? "B" : "UNKNOWN", (void *)h, at * 8, (void *)(uintptr_t)sp[0x11]); }
    return c;
}
void look_hook_c(float *h, void *site_sp) {
    InterlockedIncrement64(&g_look_calls);
    {   /* v31: the camera type comes from stubs on the game's two calls (run 29: the stack search found nothing, the game
           thread's stack isn't where Windows says). First or third person is measured per type: a third-person camera
           orbits round the player when it turns (the setter measures the orbit radius); until measured, B is guessed */
        int c = g_lookcls; g_lookcls = 2; if (c < 0 || c > 2) c = 2;
        LONG v = g_cls_tp[c], pf = g_fp_prof;
        /* v32: run 31: first and third person are the SAME camera type (B), so the orbit measurement had to start over on
           every switch (4-5 s). The camera's depth-of-field profile (+0x60) changes the moment the view does: 0.2 in first
           person (0.1 phone camera, 1.0 binoculars), 1.5 in third (11 of 11 run 31 snapshots agreed with the orbit) */
        LONG fp = pf >= 0 ? pf : v >= 0 ? !v : (c == 2 ? 1 : c == g_fp_cls);
        if (c != g_cls || fp != g_fp) { g_cls = c; g_fp = fp;
            logf_("camera: type %s = %s person (%s, profile +60 %.2f)%s", c == 0 ? "A" : c == 1 ? "B" : "unknown", fp ? "FIRST" : "THIRD", pf >= 0 ? "camera profile" : v >= 0 ? "orbit measured" : "guessed", (double)g_prof60,
                  g_headaim == 2 ? "" : g_headaim == 0 ? " (head aiming off)" : fp ? ": head aiming on" : ": the game's own camera and aiming, headset looks around"); }
        InterlockedIncrement64(&g_cc[c][fp ? 0 : 1]); }
    int aim = head_aim_now();
    int cabl = !aim && g_cab && g_headaim && !g_screen;   /* v45: first person in a vehicle: the stick's up/down is locked */
    static LONG64 s_tag = -1; static float s_d[2];
    if (!g_vr_live || !g_head_on || !g_head_ok) { s_tag = -1; g_cab_lock = 0; return; }
    if (g_noautoc && aim) h[0x3c0 / 4] = 1.0f;   /* v28: third person keeps the game's own auto-centre */
    LONG64 tag = g_pub_sets;   /* one published-frame set per game frame: cameras blending in one frame get the same delta */
    if (tag == s_tag) { h[0] += s_d[0]; h[1] += s_d[1]; return; }
    s_tag = tag; s_d[0] = s_d[1] = 0.f;
    /* v26: yaw: the game's heading carries exactly the head's yaw since the recentre (S follows it every frame), and the
       view (heading - S + head yaw) is always the game camera's own heading; a recentre (numpad 5) shifts S with the
       head yaw's zero, so it doesn't jump. v25 added head turns frame by frame and skipped the
       recentre's jump, so the aim and the view drifted apart for good (run 25). */
    float dy;   /* head aiming off: dy = -S gives the head's share of the heading back */
    AcquireSRWLockExclusive(&g_aim_lock);
    if (aim) { dy = g_head_yaw - (float)g_aim_S; while (dy > 180.f) dy -= 360.f; while (dy < -180.f) dy += 360.f; }
    else dy = -(float)g_aim_S;
    if (fabsf(dy) > 1e-4f) { g_aim_S += dy; s_d[0] = dy * 0.01745329f; }
    ReleaseSRWLockExclusive(&g_aim_lock);
    /* pitch: the game camera's pitch pulled to the head's (80% a frame): the game's own levelling and its clamp can't
       leave the aim above or below where you look; the stick's up/down is taken back the next frame */
    /* v30: run 29: shots went where the gun pointed, not to the reticle in the picture's centre: the game camera's pitch
       (which the gun follows) and the picture's (the head's) can differ. The pitch input the game needs is now scaled by
       the measured response (g_pk), and the stick's own up/down is cancelled in the same frame instead of the next */
    {   float stick = h[1] * 57.29578f;
        if (aim && g_game_pitch_ok) { float want = (g_head_pitch - g_game_pitch) * 0.8f; if (want > 25.f) want = 25.f; if (want < -25.f) want = -25.f;
            float k = g_cabw ? g_pkw : g_pk; float u = want / k; s_d[1] = (u - stick) * 0.01745329f; g_pu = u; }
        else if (cabl && g_game_pitch_ok) {   /* v45 cab: the stick's up/down taken out, the game camera's pitch pulled level (half the way each frame) */
            float want = -g_game_pitch * 0.5f; if (want > 15.f) want = 15.f; if (want < -15.f) want = -15.f;
            float u = want / g_pkc; s_d[1] = (u - stick) * 0.01745329f; g_pu = u;
            g_cab_ps += fabsf(g_game_pitch); g_cab_ss += fabsf(stick); g_cab_us += fabsf(u); InterlockedIncrement64(&g_cab_n); }
        else g_pu = stick;
        g_cab_lock = cabl && g_game_pitch_ok;
        g_pu_tag = tag; }
    h[0] += s_d[0]; h[1] += s_d[1];
    if (s_d[0] != 0.f || s_d[1] != 0.f) InterlockedIncrement64(&g_look_frames);
}
void *volatile g_look_back;
extern void look_entry(void);
__asm__(".text\n.globl look_entry\nlook_entry:\n"
        "push %rax\npush %rcx\npush %rdx\npush %r8\npush %r9\npush %r10\npush %r11\n"
        "sub $0x88, %rsp\n"
        "vmovups %xmm0, 0x20(%rsp)\nvmovups %xmm1, 0x30(%rsp)\nvmovups %xmm2, 0x40(%rsp)\n"
        "vmovups %xmm3, 0x50(%rsp)\nvmovups %xmm4, 0x60(%rsp)\nvmovups %xmm5, 0x70(%rsp)\n"
        "mov %rsi, %rcx\nlea 0xc0(%rsp), %rdx\ncall look_hook_c\n"
        "vmovups 0x20(%rsp), %xmm0\nvmovups 0x30(%rsp), %xmm1\nvmovups 0x40(%rsp), %xmm2\n"
        "vmovups 0x50(%rsp), %xmm3\nvmovups 0x60(%rsp), %xmm4\nvmovups 0x70(%rsp), %xmm5\n"
        "add $0x88, %rsp\n"
        "pop %r11\npop %r10\npop %r9\npop %r8\npop %rdx\npop %rcx\npop %rax\n"
        "jmp *g_look_back(%rip)\n");
static int install_look_hook(void) {   /* mid-function: the 13 bytes run in a stub, then our code, then back at site + 13 */
    static const uint8_t want[13] = { 0xc5, 0xf8, 0x28, 0x06, 0xc5, 0xf8, 0x59, 0x46, 0x30, 0xc5, 0xf8, 0x29, 0x06 };
    uint8_t *fn = g_base + RVA_LOOKSITE;
    if ((uintptr_t)fn & 7) { logf_("look hook: site not 8-aligned"); return 0; }
    if (memcmp(fn, want, 13) != 0) { dump_bytes("look site", fn); logf_("look hook: bytes not as expected (another mod there?); head aiming off"); return 0; }
    if (!g_hookpage) g_hookpage = alloc_near(fn);
    if (!g_hookpage || g_hookused + 64 > 4096) { logf_("look hook: no memory near the game"); return 0; }
    uint8_t *pg = g_hookpage + g_hookused; g_hookused += 64;
    memcpy(pg, want, 13);
    pg[13] = 0xff; pg[14] = 0x25; *(uint32_t *)(pg + 15) = 0; *(void **)(pg + 19) = (void *)look_entry;
    g_look_back = fn + 13; MemoryBarrier();
    FlushInstructionCache(GetCurrentProcess(), pg, 64);
    int64_t rel = (int64_t)(pg - (fn + 5));
    if (rel > 0x7fffffffLL || rel < -0x7fffffffLL) { logf_("look hook: hook memory too far away"); return 0; }
    uint64_t q; memcpy(&q, fn, 8); uint8_t nb[8]; memcpy(nb, fn, 8); nb[0] = 0xe9; *(int32_t *)(nb + 1) = (int32_t)rel; uint64_t nq; memcpy(&nq, nb, 8);
    DWORD old; if (!VirtualProtect(fn, 8, PAGE_EXECUTE_READWRITE, &old)) { logf_("look hook: VirtualProtect failed %lu", GetLastError()); return 0; }
    static HANDLE hs[2048]; int nh = 0, done = 0;
    for (int tries = 0; tries < 50 && !done; tries++) {
        if (suspend_all(hs, 2048, &nh, (uintptr_t)fn, (uintptr_t)fn + 13)) { InterlockedCompareExchange64((volatile LONG64 *)fn, (LONG64)nq, (LONG64)q); done = 1; }
        resume_all(hs, nh); if (!done) Sleep(1);
    }
    VirtualProtect(fn, 8, old, &old); FlushInstructionCache(GetCurrentProcess(), fn, 8);
    if (!done) { logf_("look hook: no safe moment to hook"); return 0; }
    logf_("look hook: in at game +0x%x (camera look input): head aiming %s (numpad 2), game auto-centre held off", RVA_LOOKSITE, g_headaim ? "ON" : "off");
    return 1;
}
/* v31: the game's two calls of the look function (camera type A at +0x3220cd3, B at +0x420a142) go through small stubs
   that note the camera type, then jump to the look function as before (LarpCity's hook on it still runs) */
static void install_call_stubs(void) {
    static const uint32_t sites[2] = { 0x3220cd3, 0x420a142 };
    for (int k = 0; k < 2; k++) {
        uint8_t *cs = g_base + sites[k]; uint8_t *fn = g_base + 0xe4e3d0;
        if (cs[0] != 0xe8 || cs + 5 + *(int32_t *)(cs + 1) != fn) { dump_bytes("look call", cs); logf_("camera type stub %c: call not as expected; skipped", 'A' + k); continue; }
        if (!g_hookpage || g_hookused + 64 > 4096) { logf_("camera type stub: no memory near the game"); return; }
        uint8_t *pg = g_hookpage + g_hookused; g_hookused += 64; int o = 0;
        pg[o++] = 0x48; pg[o++] = 0xb8; *(void **)(pg + o) = (void *)&g_lookcls; o += 8;      /* mov rax, &g_lookcls */
        pg[o++] = 0xc7; pg[o++] = 0x00; *(uint32_t *)(pg + o) = (uint32_t)k; o += 4;            /* mov dword [rax], k */
        pg[o++] = 0xff; pg[o++] = 0x25; *(uint32_t *)(pg + o) = 0; o += 4; *(void **)(pg + o) = (void *)fn; o += 8;   /* jmp [fn] */
        FlushInstructionCache(GetCurrentProcess(), pg, 64);
        int64_t rel = (int64_t)(pg - (cs + 5));
        if (rel > 0x7fffffffLL || rel < -0x7fffffffLL) { logf_("camera type stub: memory too far away"); continue; }
        DWORD old; if (!VirtualProtect(cs, 5, PAGE_EXECUTE_READWRITE, &old)) { logf_("camera type stub: VirtualProtect failed %lu", GetLastError()); continue; }
        static HANDLE hs[2048]; int nh = 0, done = 0;
        for (int tries = 0; tries < 50 && !done; tries++) {
            if (suspend_all(hs, 2048, &nh, (uintptr_t)cs, (uintptr_t)cs + 5)) { int32_t r32 = (int32_t)rel; memcpy(cs + 1, &r32, 4); done = 1; }
            resume_all(hs, nh); if (!done) Sleep(1); }
        VirtualProtect(cs, 5, old, &old); FlushInstructionCache(GetCurrentProcess(), cs, 5);
        logf_("camera type stub %c: %s", 'A' + k, done ? "in" : "FAILED (threads busy there)");
    }
}
/* v50: grcViewport::Perspective at game+0x51d15d0 (rcx viewport, xmm1 vertical FOV in degrees, xmm2 aspect (0 = from the
   viewport's window), xmm3 near, stack: far, a flag byte). It stores aspect at +0x6dc, fov at +0x6d8, tan(fov/2) at +0x6f4,
   aspect * that at +0x6f0 and rebuilds the projection. With the lens on, every viewport that would get the picture's own
   16:9 shape gets the headset's shape: the game draws exactly the headset's view into the same 3840x2160 picture, and the
   eye pass reads it back with the same shape. */
#define RVA_PERSP 0x51d15d0u
typedef uint64_t (*persp_t)(void *vp, float fovy, float aspect, float zn, float zf, int flag);
static persp_t g_persp_tramp;
static uint64_t hk_persp(void *vp, float fovy, float aspect, float zn, float zf, int flag) {
    float la = g_lens_asp; int ok = la > 1.05f && la < 1.70f;
    int act = g_lens && ok && g_vr_live && g_out_on && !g_screen && g_fovlock;
    int mine = ok && fabsf(aspect - la) < 0.0005f;   /* a shape this hook gave earlier, handed back by the game */
    InterlockedIncrement64(&g_persp_calls);
    if ((aspect > 1.70f && aspect < 1.86f) || mine) {
        InterlockedIncrement64(&g_persp_169);
        if (act) { InterlockedIncrement64(&g_persp_over); g_persp_applied = la; return g_persp_tramp(vp, fovy, la, zn, zf, flag); }
        g_persp_applied = 0.f;
        return g_persp_tramp(vp, fovy, mine ? (O.bh ? (float)O.bw / (float)O.bh : 1.7778f) : aspect, zn, zf, flag); }
    uint64_t r = g_persp_tramp(vp, fovy, aspect, zn, zf, flag);
    if (aspect == 0.f) { float a = *(float *)((uint8_t *)vp + 0x6dc);   /* the game worked the shape out from the viewport's window */
        if (a > 1.70f && a < 1.86f) { InterlockedIncrement64(&g_persp_169);
            if (act) { InterlockedIncrement64(&g_persp_over); g_persp_applied = la; r = g_persp_tramp(vp, fovy, la, zn, zf, flag); }
            else g_persp_applied = 0.f; } }
    return r;
}
/* ---- v68: arm recorder (read-only) ----
   The game names bones by a hash of their names (SKEL_R_Hand = 0xb35aba83, PH_R_Hand = 0x81d2d8be, IK_R_Hand =
   0x04666f78 ..). The functions below are the ones in the game file that use the right arm's and hand's hashes (tags:
   I IK_R_Hand, P PH_R_Hand, H SKEL_R_Hand, F forearm, U upper arm, C clavicle; small letters = the left hand's). Each
   gets a pass-through hook: a stub saves the argument registers, calls arm_rec, puts them back and runs the function
   as it was. Nothing in the game is changed. Recorded: how often each runs, who calls it, and on request (a view
   change, or Shift+F12) the arguments and the memory they point at, so the arm's placement code can be found. */
typedef struct { uint32_t rva; int keep; uint8_t want[16]; const char *tags; } armsite_t;
static const armsite_t g_armsites[] = {
    { 0x5fb170u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x54 }, "HFUh" },
    { 0x939030u, 10, { 0x56, 0x57, 0x53, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00 }, "IPHFUCiph" },
    { 0xaaa3c0u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x54 }, "Ii" },
    { 0xb22f70u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "HFUCh" },
    { 0xdeccb0u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "PHFUph" },
    { 0x11e1440u, 7, { 0x56, 0x57, 0x53, 0x48, 0x83, 0xec, 0x30 }, "IPHCiph" },
    { 0x1ba0e40u, 5, { 0x41, 0x56, 0x56, 0x57, 0x55 }, "HFUh" },
    { 0x1cf5a20u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "PHUph" },
    { 0x1d825c0u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x54 }, "HFUh" },
    { 0x1e42ed0u, 5, { 0x41, 0x56, 0x56, 0x57, 0x53 }, "HFCh" },
    { 0x1f9dfe0u, 5, { 0x41, 0x57, 0x41, 0x56, 0x56 }, "HFUh" },
    { 0x21264b0u, 5, { 0x41, 0x57, 0x41, 0x56, 0x56 }, "HFUCh" },
    { 0x2429730u, 5, { 0x56, 0x48, 0x83, 0xec, 0x20 }, "HFUCh" },
    { 0x29620f0u, 7, { 0x56, 0x57, 0x53, 0x48, 0x83, 0xec, 0x20 }, "IPip" },
    { 0x2be26a0u, 5, { 0x56, 0x48, 0x83, 0xec, 0x20 }, "HFUh" },
    { 0x30c3b00u, 5, { 0x41, 0x56, 0x56, 0x57, 0x53 }, "HFUCh" },
    { 0x30c3f10u, 7, { 0x56, 0x57, 0x53, 0x48, 0x83, 0xec, 0x20 }, "HFCh" },
    { 0x31843b0u, 8, { 0x56, 0x57, 0x55, 0x53, 0x48, 0x83, 0xec, 0x28 }, "IPHFUCiph" },
    { 0x31bbe40u, 5, { 0x41, 0x56, 0x56, 0x57, 0x55 }, "Ii" },
    { 0x351b4e0u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "HFUCh" },
    { 0x37692d0u, 7, { 0x56, 0x57, 0x53, 0x48, 0x83, 0xec, 0x20 }, "HFUCh" },
    { 0x37ac080u, 5, { 0x41, 0x57, 0x41, 0x56, 0x56 }, "IHih" },
    { 0x3c81820u, 5, { 0x41, 0x57, 0x41, 0x56, 0x56 }, "IPHiph" },
    { 0x4131150u, 8, { 0x56, 0x57, 0x55, 0x53, 0x48, 0x83, 0xec, 0x28 }, "IPHFUCiph" },
    { 0x41371b0u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x54 }, "HFUh" },
    { 0x4139950u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "HFUh" },
    { 0x42bf7b0u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x54 }, "HFUh" },
    { 0x42d2030u, 5, { 0x56, 0x48, 0x83, 0xec, 0x20 }, "Ii" },
    { 0x42f1c20u, 11, { 0x56, 0x57, 0x55, 0x53, 0x48, 0x81, 0xec, 0xb8, 0x01, 0x00, 0x00 }, "HFUC" },
    { 0x43c1900u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x54 }, "Ii" },
    { 0x4cc2bd0u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "IUCi" },
    { 0x4cce240u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "IHFUih" },
    { 0x4cde660u, 5, { 0x41, 0x57, 0x41, 0x56, 0x56 }, "IPHph" },
    { 0x504a100u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "PHFUCph" },
    { 0x5525a40u, 6, { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55 }, "IPHFUCiph" },
    { 0x5a838f0u, 5, { 0x56, 0x48, 0x83, 0xec, 0x20 }, "I" },
    { 0x5bface0u, 5, { 0x56, 0x48, 0x83, 0xec, 0x30 }, "FUC" },
    { 0x5c316f0u, 5, { 0x41, 0x56, 0x56, 0x57, 0x53 }, "IPHiph" },
    { 0x5ded7b0u, 5, { 0x56, 0x48, 0x83, 0xec, 0x30 }, "FUC" },
};
#define ARM_N ((int)(sizeof g_armsites / sizeof g_armsites[0]))
#define ARM_MEM 0x180
#define ARM_SUB 8
#define ARM_SUBLEN 0x80
typedef struct {
    volatile LONG64 calls; volatile LONG hooked, busy, snapgen, nobj, nret, have;
    void *volatile tramp;
    uint64_t obj[4], ret[4];
    /* the last snapshot */
    uint64_t regs[8]; uint32_t tid; uint64_t tick; uint8_t memok[2]; uint8_t mem[2][ARM_MEM];
    uint16_t suboff[ARM_SUB]; uint8_t nsub; uint8_t sub[ARM_SUB][ARM_SUBLEN]; float cam[16];
} armrec_t;
static armrec_t g_arm[64];
static volatile LONG g_arm_gen, g_arm_on;
static int arm_read(uint64_t p, void *dst, size_t n) {   /* a read that cannot fault */
    SIZE_T got = 0; if (p < 0x10000 || p > 0x7ffffffff000ull) return 0;
    return ReadProcessMemory(GetCurrentProcess(), (const void *)(uintptr_t)p, dst, n, &got) && got == n;
}
/* called by every stub, on the game's threads. regs: rax, r11, r10, r9, r8, rdx, rcx, return address */
static void arm_rec(uint32_t site, uint64_t *regs) {
    armrec_t *a = &g_arm[site & 63];
    InterlockedIncrement64(&a->calls);
    LONG gen = g_arm_gen;
    if (a->snapgen == gen && a->nobj >= 4 && a->nret >= 4) return;
    if (InterlockedCompareExchange(&a->busy, 1, 0) != 0) return;
    {   uint64_t o = regs[6], r = regs[7]; int i, n;
        n = a->nobj; if (n > 4) n = 4; for (i = 0; i < n; i++) if (a->obj[i] == o) break; if (i == n && n < 4) { a->obj[n] = o; a->nobj = n + 1; } else if (i == n) a->nobj = 5;
        n = a->nret; if (n > 4) n = 4; for (i = 0; i < n; i++) if (a->ret[i] == r) break; if (i == n && n < 4) { a->ret[n] = r; a->nret = n + 1; } else if (i == n) a->nret = 5; }
    if (a->snapgen != gen) {
        memcpy(a->regs, regs, sizeof a->regs); a->tid = GetCurrentThreadId(); a->tick = GetTickCount64();
        a->memok[0] = (uint8_t)arm_read(regs[6], a->mem[0], ARM_MEM); a->memok[1] = (uint8_t)arm_read(regs[5], a->mem[1], ARM_MEM);
        a->nsub = 0;
        if (a->memok[0]) for (int o = 0; o < 0x100 && a->nsub < ARM_SUB; o += 8) { uint64_t q; memcpy(&q, a->mem[0] + o, 8);
            if (q > 0x100000 && q < 0x7ffffffff000ull && !(q & 7) && arm_read(q, a->sub[a->nsub], ARM_SUBLEN)) { a->suboff[a->nsub] = (uint16_t)o; a->nsub++; } }
        memcpy(a->cam, g_base + RVA_PUBFRAME, sizeof a->cam);
        a->have = 1; a->snapgen = gen; }
    InterlockedExchange(&a->busy, 0);
}
static uint8_t *arm_stub(uint8_t *p, uint32_t site, void **slot_out) {
    static const uint8_t pre[] = { 0x51, 0x52, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53, 0x50,          /* push rcx rdx r8 r9 r10 r11 rax */
        0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00,                                                             /* sub rsp, 0x80 */
        0x0f, 0x11, 0x44, 0x24, 0x20, 0x0f, 0x11, 0x4c, 0x24, 0x30, 0x0f, 0x11, 0x54, 0x24, 0x40,             /* movups [rsp+0x20..], xmm0-5 */
        0x0f, 0x11, 0x5c, 0x24, 0x50, 0x0f, 0x11, 0x64, 0x24, 0x60, 0x0f, 0x11, 0x6c, 0x24, 0x70 };
    static const uint8_t post[] = { 0x0f, 0x10, 0x44, 0x24, 0x20, 0x0f, 0x10, 0x4c, 0x24, 0x30, 0x0f, 0x10, 0x54, 0x24, 0x40,
        0x0f, 0x10, 0x5c, 0x24, 0x50, 0x0f, 0x10, 0x64, 0x24, 0x60, 0x0f, 0x10, 0x6c, 0x24, 0x70,             /* movups xmm0-5, [rsp+0x20..] */
        0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00,                                                             /* add rsp, 0x80 */
        0x58, 0x41, 0x5b, 0x41, 0x5a, 0x41, 0x59, 0x41, 0x58, 0x5a, 0x59,                                     /* pop rax r11 r10 r9 r8 rdx rcx */
        0xff, 0x25, 0x00, 0x00, 0x00, 0x00 };                                                                 /* jmp [rip+0]: the function as it was */
    memcpy(p, pre, sizeof pre); p += sizeof pre;
    *p++ = 0xb9; memcpy(p, &site, 4); p += 4;                                                                 /* mov ecx, site */
    { static const uint8_t lea[] = { 0x48, 0x8d, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00 }; memcpy(p, lea, sizeof lea); p += sizeof lea; }   /* lea rdx, [rsp+0x80] */
    *p++ = 0x48; *p++ = 0xb8; { void *f = (void *)arm_rec; memcpy(p, &f, 8); p += 8; }                        /* mov rax, arm_rec */
    *p++ = 0xff; *p++ = 0xd0;                                                                                 /* call rax */
    memcpy(p, post, sizeof post); p += sizeof post;
    *slot_out = p; memset(p, 0, 8); p += 8;
    return p;
}
static void arm_install(void) {   /* the watcher thread, once, after the camera hooks */
    char path[MAX_PATH]; strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-noarm.txt");
    if (GetFileAttributesA(path) != INVALID_FILE_ATTRIBUTES) { logf_("arm recorder: switched off by the file vrprobe-noarm.txt: no hooks on the game's arm code"); return; }
    uint8_t *stubs = (uint8_t *)VirtualAlloc(0, 160 * 64, MEM_RESERVE | MEM_COMMIT, PAGE_EXECUTE_READWRITE);
    uint8_t *slots = (uint8_t *)alloc_near(g_base);
    if (!stubs || !slots) { logf_("arm recorder: no memory for the hooks: off"); return; }
    uint8_t *sp = g_hookpage; int su = g_hookused; g_hookpage = slots; g_hookused = 0;
    int n = 0; char miss[512]; int mo = 0; miss[0] = 0;
    for (int i = 0; i < ARM_N && i < 64; i++) { const armsite_t *s = &g_armsites[i];
        uint8_t *st = stubs + i * 160; void *slot = 0; char nm[48];
        arm_stub(st, (uint32_t)i, &slot);
        FlushInstructionCache(GetCurrentProcess(), st, 160);
        if (g_hookused + 64 > 4096) { uint8_t *more = (uint8_t *)alloc_near(g_base); if (!more) break; g_hookpage = more; g_hookused = 0; }
        sprintf(nm, "arm recorder %x", s->rva);
        if (install_jmp_hook(nm, g_base + s->rva, s->want, s->keep, (void *)st, (void *volatile *)slot)) { g_arm[i].hooked = 1; g_arm[i].tramp = *(void **)slot; n++; }
        else if (mo < (int)sizeof miss - 12) mo += sprintf(miss + mo, " %x", s->rva);
    }
    g_hookpage = sp; g_hookused = su;
    g_arm_on = n > 0;
    logf_("arm recorder: %d of %d functions of the game's arm and hand code are watched (read-only)%s%s. A snapshot is taken at each view change and on Shift+F12, into vrprobe-arm.bin",
          n, ARM_N, mo ? "; not hooked:" : "", miss);
}
/* key thread, every 10 ms: asks for snapshots and writes them out */
static void arm_poll(int focus) {
    if (!g_arm_on) return;
    static uint64_t reqms, statems, lastlog; static LONG laststate = -1, snapstate = -2, nauto, nkey; static int pending, shotwas = -1, reason; static HANDLE file;
    static LONG64 lcalls[64], pcalls[64];
    uint64_t now = GetTickCount64();
    LONG state = (g_fp ? 1 : 0) | (g_weap ? 2 : 0) | (g_aimcam ? 4 : 0) | (g_cab ? 8 : 0) | (g_phone ? 16 : 0) | (g_vr_live ? 32 : 0);
    if (state != laststate) { laststate = state; statems = now; }
    int shot = focus && (GetAsyncKeyState(VK_F12) & 0x8000) != 0 && (GetAsyncKeyState(VK_SHIFT) & 0x8000) != 0; if (shotwas < 0) shotwas = shot;
    if (!pending) {
        if (shot && !shotwas && nkey < 24) { nkey++; pending = 1; reason = 1; MessageBeep(MB_OK); }
        else if (state != snapstate && now - statems > 1500 && nauto < 12 && g_pub_sets > 0) { nauto++; pending = 1; reason = 0; }
        if (pending) { snapstate = state; reqms = now; for (int i = 0; i < ARM_N && i < 64; i++) pcalls[i] = g_arm[i].calls; InterlockedIncrement(&g_arm_gen); }
    } else if (now - reqms >= 1500) {   /* 1.5 s for every function that runs in this state to pass by */
        pending = 0;
        if (!file) { char path[MAX_PATH]; strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-arm.bin");
            file = CreateFileA(path, GENERIC_WRITE, FILE_SHARE_READ, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, 0); if (file == INVALID_HANDLE_VALUE) file = 0; }
        LONG gen = g_arm_gen; int ran = 0; char line[1400]; int lo = 0; line[0] = 0;
        for (int i = 0; i < ARM_N && i < 64; i++) { armrec_t *a = &g_arm[i]; if (!a->hooked) continue;
            LONG64 d = a->calls - pcalls[i];
            if (a->snapgen != gen) continue;
            for (int w = 0; w < 200 && InterlockedCompareExchange(&a->busy, 1, 0) != 0; w++) Sleep(0);
            ran++;
            if (lo < (int)sizeof line - 40) lo += sprintf(lo + line, " %x:%lld", g_armsites[i].rva, (long long)d);
            if (file) { DWORD wr; struct { char magic[4]; uint32_t gen, site, rva, state, reason, tid, nsub; uint64_t tick, calls; uint64_t regs[8]; uint8_t memok[2], pad[6]; uint16_t suboff[ARM_SUB]; float cam[16]; } hd;
                memset(&hd, 0, sizeof hd); memcpy(hd.magic, "ARM1", 4); hd.gen = (uint32_t)gen; hd.site = (uint32_t)i; hd.rva = g_armsites[i].rva; hd.state = (uint32_t)snapstate; hd.reason = (uint32_t)reason;
                hd.tid = a->tid; hd.nsub = a->nsub; hd.tick = a->tick; hd.calls = (uint64_t)a->calls; memcpy(hd.regs, a->regs, sizeof hd.regs); hd.memok[0] = a->memok[0]; hd.memok[1] = a->memok[1];
                memcpy(hd.suboff, a->suboff, sizeof hd.suboff); memcpy(hd.cam, a->cam, sizeof hd.cam);
                WriteFile(file, &hd, sizeof hd, &wr, 0); WriteFile(file, a->mem, sizeof a->mem, &wr, 0); WriteFile(file, a->sub, sizeof a->sub, &wr, 0); }
            InterlockedExchange(&a->busy, 0); }
        if (file) FlushFileBuffers(file);
        logf_("arm recorder: snapshot %ld (%s; first person %d, weapon out %d, aiming %d, in a vehicle's cab %d, phone %d): %d functions ran in 1.5 s (calls):%s",
              (long)gen, reason ? "Shift+F12" : "view change", (int)(snapstate & 1), (int)(snapstate >> 1 & 1), (int)(snapstate >> 2 & 1), (int)(snapstate >> 3 & 1), (int)(snapstate >> 4 & 1), ran, line);
    }
    shotwas = shot;
    if (now - lastlog >= 30000) {   /* every 30 s: how often each function ran, and whether it has one caller / one object or several */
        char line[1800]; int lo = 0; line[0] = 0; double secs = lastlog ? (double)(now - lastlog) / 1000.0 : 0.0; lastlog = now;
        if (secs > 0.0) { for (int i = 0; i < ARM_N && i < 64; i++) { armrec_t *a = &g_arm[i]; LONG64 c = a->calls, d = c - lcalls[i]; lcalls[i] = c;
                if (d > 0 && lo < (int)sizeof line - 60) lo += sprintf(line + lo, " %x:%.0f/s(%ldc,%ldo)", g_armsites[i].rva, (double)d / secs, (long)a->nret, (long)a->nobj); }
            logf_("arm recorder last 30 s (calls a second; callers, objects seen, 5 = more than 4):%s", lo ? line : " none of the watched functions ran"); }
        else for (int i = 0; i < ARM_N && i < 64; i++) lcalls[i] = g_arm[i].calls;
    }
}
static int install_cam_hook(void) {
    static const uint8_t want_cam[8] = { 0x56, 0x48, 0x81, 0xec, 0xa0, 0x00, 0x00, 0x00 };   /* push rsi; sub rsp, 0xa0 */
    static const uint8_t want_mtx[10] = { 0x48, 0x83, 0xec, 0x78, 0xc5, 0x78, 0x29, 0x64, 0x24, 0x60 }; /* sub rsp,0x78; vmovaps [rsp+0x60],xmm12 */
    install_jmp_hook("published-frame setter", g_base + RVA_SETMTX, want_mtx, 10, (void *)hk_setmtx, (void *volatile *)&g_setmtx_tramp);
    if (!g_setmtx_tramp) g_early = 0;
    install_jmp_hook("viewport camera setter", g_base + RVA_SETCAM, want_cam, 8, (void *)hk_setcam, (void *volatile *)&g_setcam_tramp);
    if (!g_setcam_tramp) { g_early = 0; return 0; }
    install_look_hook();
    install_call_stubs();
    {   static const uint8_t want_persp[5] = { 0x56, 0x48, 0x83, 0xec, 0x30 };   /* push rsi; sub rsp, 0x30 */
        (void)want_persp; (void)hk_persp;   /* v51: the lens is shelved (run 49: the tester saw the picture go blurry with it): the hook is not put in */
        logf_("lens: shelved, the game's own picture shape (no hook)"); }
    logf_("TEST 5 ready (%s mode). Headset turns the camera and shows the game; numpad 3 headset picture on/off, 7 FOV lock size, / depth of field on/off, * screen mode, + VR stop/start, - level view on/off, 1 head on/off, 5 recentre, 4 3D mode (3D / depth picture / mono), 6 3D strength, 8 headset sharpening, 2 head aiming, 0 head prediction on/off, 9 sights eye, . zoom on/off, F11 old / new edge fill (3D), F12 car mirrors windows / flat, Ctrl+F12 record a reflection sample. NumLock on, game window in front.",
          g_early ? "EARLY: the game's camera frame" : "LATE: drawn view only");
    return 1;
}
/* v60: the numpad choices are kept in mods\vrprobe-settings.txt (name = value lines) and put back at the next start.
   Not kept: VR on/off, headset picture, head tracking, screen mode, FOV lock step (session switches). */
static struct { const char *name; volatile LONG *v; LONG lo, hi; } g_saved[] = {
    { "3d_mode", &g_st_mode, 0, 1 }, { "3d_strength", &g_st_str, 0, 5 }, { "head_aiming", &g_headaim, 0, 2 }, { "sharpening", &g_sharp, 0, 4 },
    { "leaning", &g_lean, 0, 3 }, { "sights_eye", &g_domeye, 0, 2 }, { "depth_of_field_off", &g_doftest, 0, 3 }, { "zoom", &g_zoom_on, 0, 1 }, { "hud", &g_hud, 0, 6 } };
#define N_SAVED ((int)(sizeof g_saved / sizeof g_saved[0]))
static void settings_path(char *path) { strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-settings.txt"); }
static void settings_load(void) {
    char path[MAX_PATH], buf[1024]; DWORD got = 0; int n = 0; settings_path(path);
    HANDLE f = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, 0, OPEN_EXISTING, 0, 0);
    if (f == INVALID_HANDLE_VALUE) { logf_("saved settings: no file yet (vrprobe-settings.txt): defaults; it is written when a numpad choice changes"); return; }
    if (!ReadFile(f, buf, sizeof buf - 1, &got, 0)) got = 0; buf[got] = 0; CloseHandle(f);
    for (char *ln = buf; ln && *ln; ) {
        char *nx = strchr(ln, '\n'); if (nx) *nx++ = 0;
        char *eq = strchr(ln, '=');
        if (eq && ln[0] != ';' && ln[0] != '#') {
            *eq = 0; char *k = ln; while (*k == ' ' || *k == '\t') k++; char *ke = eq; while (ke > k && (ke[-1] == ' ' || ke[-1] == '\t')) *--ke = 0;
            if (!strcmp(k, "hud_middle")) { const char *e1 = eq + 1; while (*e1 == ' ' || *e1 == '\t') e1++; float a = (float)atof(e1); while (*e1 && *e1 != ' ' && *e1 != '\t') e1++; float b = (float)atof(e1); if (a >= 0.02f && a <= 0.5f && b >= 0.02f && b <= 0.5f) { g_hud_mid[0] = a; g_hud_mid[1] = b; n++; } }
            else for (int i = 0; i < N_SAVED; i++) if (!strcmp(k, g_saved[i].name)) { long v = strtol(eq + 1, 0, 10);
                if (v >= g_saved[i].lo && v <= g_saved[i].hi) { *g_saved[i].v = (LONG)v; n++; } }
        }
        ln = nx;
    }
    char tmp[64]; logf_("saved settings: %d values read from vrprobe-settings.txt (3D %s, strength %.0f%%, head aiming %ld, sharpening %ld%%, leaning %ld, sights eye %ld, depth of field %s, zoom %s, HUD %s, HUD middle %.2f x %.2f)",
        n, g_st_mode == 1 ? "on" : "off (mono)", g_st_strs[g_st_str % 6] * 100.f, (long)g_headaim, (long)g_sharp * 25, (long)g_lean, (long)g_domeye, g_doftest ? "removed" : "the game's own", g_zoom_on ? "on" : "off", hud_name(g_hud, tmp), g_hud_mid[0], g_hud_mid[1]);
}
static void settings_save(void) {
    char path[MAX_PATH], buf[1024]; int n = 0; settings_path(path);
    n += snprintf(buf + n, sizeof buf - n, "; vrprobe: your numpad choices, written when one changes and read at the start. Delete this file for the defaults.\r\n");
    for (int i = 0; i < N_SAVED; i++) { LONG v = *g_saved[i].v; if (v < g_saved[i].lo || v > g_saved[i].hi) continue;   /* e.g. the depth picture and AER are not kept */
        n += snprintf(buf + n, sizeof buf - n, "%s = %ld\r\n", g_saved[i].name, (long)v); }
    n += snprintf(buf + n, sizeof buf - n, "hud_middle = %.3f %.3f\r\n", g_hud_mid[0], g_hud_mid[1]);
    HANDLE f = CreateFileA(path, GENERIC_WRITE, FILE_SHARE_READ, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, 0); DWORD wr = 0;
    if (f == INVALID_HANDLE_VALUE) { logf_("saved settings: could not write vrprobe-settings.txt (error %lu)", GetLastError()); return; }
    WriteFile(f, buf, (DWORD)n, &wr, 0); CloseHandle(f);
    logf_("saved settings: written (%d bytes)", n);
}
static int game_has_focus(void) {
    HWND w = GetForegroundWindow(); DWORD pid = 0;
    if (w) GetWindowThreadProcessId(w, &pid);
    return pid == GetCurrentProcessId();
}
static DWORD WINAPI key_thread(LPVOID unused) {
    (void)unused;
    /* hold 4/6/8/2 to turn smoothly (60 deg/s); tap 5 reset, 0 auto look-around, 7 DLSS-reset diagnostic.
       Keys count only while the game window has focus. */
    static const int keys[15] = { VK_NUMPAD4, VK_NUMPAD6, VK_NUMPAD8, VK_NUMPAD2, VK_NUMPAD5, VK_NUMPAD0, VK_NUMPAD9, VK_NUMPAD1, VK_NUMPAD3, VK_NUMPAD7, VK_DIVIDE, VK_MULTIPLY, VK_ADD, VK_SUBTRACT, VK_DECIMAL };
    int down[15];
    for (int i = 0; i < 15; i++) down[i] = (GetAsyncKeyState(keys[i]) & 0x8000) != 0;   /* baseline: no action for keys already down */
    uint64_t lastlog = GetTickCount64(), last = lastlog; int moving = 0, focuswarned = 0;
    LONG64 lm = 0, lo = 0, lc = 0;
    for (;;) {
        Sleep(10);
        uip_poll();   /* v39 */
        {   /* v65: F11 (free in Vodka: F5-F10 are its own) switches the edge fill, to compare in the headset */
            static int f11was = -1; int f11 = game_has_focus() && (GetAsyncKeyState(VK_F11) & 0x8000) != 0;
            if (f11was < 0) f11was = f11;
            int f11c = (GetAsyncKeyState(VK_CONTROL) & 0x8000) != 0, f11s = (GetAsyncKeyState(VK_SHIFT) & 0x8000) != 0;
            if (f11 && !f11was && f11c) { g_sense = !g_sense;   /* v68 */
                logf_("key Ctrl+F11: Sense controllers %s", g_sense ? "ON: they act as a gamepad and are drawn" : "OFF: no buttons from them, no markers"); }
            else if (f11 && !f11was && f11s) { g_hm_on = !g_hm_on;
                logf_("key Shift+F11: hand markers %s", g_hm_on ? "ON" : "OFF (the controllers still act as a gamepad)"); }
            else if (f11 && !f11was) { g_fill = !g_fill;
                logf_("key F11: edge fill %s", g_fill ? "NEW (v65): the strip beside near things carries the background on, edges one depth texel wider, depth read where its samples sit, tighter edge test" : "OLD (as up to v64): the strip is one background colour per row"); }
            f11was = f11; }
        {   /* v67: F12 switches car mirrors between windows and flat (with Ctrl held it is the probe's sample key) */
            static int f12w = -1; int f12 = game_has_focus() && (GetAsyncKeyState(VK_F12) & 0x8000) != 0;
            if (f12w < 0) f12w = f12;
            if (f12 && !f12w && !(GetAsyncKeyState(VK_CONTROL) & 0x8000) && !(GetAsyncKeyState(VK_SHIFT) & 0x8000)) { g_mir = !g_mir;
                logf_("key F12: car mirrors %s", g_mir ? "WINDOWS (v67): mirror glass is given the depth of a point 10 m behind it" : "FLAT (as up to v66): the mirror's picture sits on its glass"); }
            f12w = f12; }
        uint64_t now = GetTickCount64(); float dt = (now - last) / 1000.f; last = now;
        int focus = game_has_focus();
        rp_poll(focus);   /* v66 */
        arm_poll(focus);   /* v68 */
        int d[15];
        for (int i = 0; i < 15; i++) d[i] = focus && (GetAsyncKeyState(keys[i]) & 0x8000) != 0;
        if (!focus && !focuswarned) { int any = 0; for (int i = 0; i < 15; i++) if (GetAsyncKeyState(keys[i]) & 0x8000) any = 1;
            if (any) { logf_("numpad pressed while the game window is not in front: ignored"); focuswarned = 1; } }
        float rate = 60.f * dt; int was = moving; moving = 0;
        if (d[0] && !down[0]) { LONG m = g_st_mode; g_st_mode = m == 1 ? 0 : m == 0 ? 2 : m == 2 ? 3 : 1;   /* v38: 3D -> mono -> depth picture -> AER -> 3D */
            logf_("key 4: %s", st_mode_name(g_st_mode)); }
        if (d[1] && !down[1]) { g_st_str = (g_st_str + 1) % 6; logf_("key 6: 3D and AER strength %.0f%% of your IPD", g_st_strs[g_st_str] * 100.f); }
        if (d[3] && !down[3]) { g_headaim = (g_headaim + 1) % 3;
            logf_("key 2: head aiming %s", g_headaim == 1 ? "FIRST PERSON ONLY (default)" : g_headaim == 2 ? "in EVERY camera (v27 behaviour)" : "off (aim with the stick only)"); }
        if (d[2] && !down[2]) { g_sharp = (g_sharp + 1) % 5; logf_("key 8: headset sharpening %ld%% ", g_sharp * 25); }
        if (g_yaw > 180.f) g_yaw -= 360.f; if (g_yaw < -180.f) g_yaw += 360.f;
        if (was && !moving) logf_("turned to yaw %.0f pitch %.0f", g_yaw, g_pitch);
        if (d[4] && !down[4]) { g_yaw = 0.f; g_pitch = 0.f; g_sweep = 0; g_recentre = 1; g_zoom_reset = 1; logf_("key 5: reset and recentre the headset"); }
        if (d[8] && !down[8]) { g_out_on = !g_out_on; logf_("key 3: headset output %s", g_out_on ? "ON" : "off"); }
        if (d[7] && !down[7]) { g_head_on = !g_head_on; logf_("key 1: head tracking %s", g_head_on ? "ON" : "off"); }
        if (d[5] && !down[5]) { LONG m = g_lean; g_lean = m == 1 ? 2 : m == 2 ? 3 : m == 3 ? 0 : 1; logf_("key 0: leaning (head movement moves the camera) %s", lean_name(g_lean)); }   /* v45: was head prediction on/off */
        if (d[6] && !down[6]) { LONG de = g_domeye; g_domeye = de == 1 ? 2 : de == 2 ? 0 : 1;   /* v51: numpad 9 was the lens (shelved, run 49: blurry) */
            logf_("key 9: sights eye %s", g_domeye == 1 ? "RIGHT (default): while aiming on foot the right eye sees the game's own picture, sights lined up" : g_domeye == 2 ? "LEFT: while aiming on foot the left eye sees the game's own picture" : "off: both eyes shifted, as before v51"); }
        if (d[9] && !down[9] && g_lockfov_full > 30.f) {   /* v22: full + overscan -> full (v21) -> 95 -> 85 -> the game's own */
            LONG step = g_fovstep = (g_fovstep + 1) % 5; float full = g_lockfov_full;
            if (step == 4) { g_fovlock = 0; logf_("key 7: FOV lock off: the game's own FOV"); }
            else { float v = step == 0 ? full + 2.f * (float)g_overscan : step == 1 ? full : step == 2 ? 95.f : 85.f;
                if (v > 125.f) v = 125.f; if (step >= 2 && v > full) v = full; g_lockfov = v; g_fovlock = 1;
                logf_("key 7: FOV lock %.1f deg tall%s", v, step == 0 ? " (headset view plus edge-fill margin, default)" : step == 1 ? " (exactly the headset, v21)" : ""); } }
        if (d[10] && !down[10]) { g_doftest = g_doftest ? 0 : 3; logf_("key /: depth of field %s", g_doftest ? "OFF (removed)" : "ON (the game's own)"); }
        if (d[11] && !down[11]) { g_screen = !g_screen; logf_("key *: screen mode %s", g_screen ? "ON (flat 60 deg screen, the game's own camera and FOV, no head aiming)" : "off (back to VR)"); }
        if (g_lockfov == 0.f && g_vrsys && g_vr_live && O.ok) {   /* the headset's full view, tall, for the game picture's shape (v35: was fixed 16:9) */
            float asp = O.bh ? (float)O.bw / (float)O.bh : 1.7778f; if (asp < 0.5f || asp > 4.f) asp = 1.7778f;
            typedef void (*projraw_t)(int32_t eye, float *l, float *r, float *t, float *b);
            float m = 0.f, mlr = 0.f, mtb = 0.f;
            for (int e = 0; e < 2; e++) { float l, r, t, b; ((projraw_t)g_vrsys[2])(e, &l, &r, &t, &b);
                float v[4] = { fabsf(t), fabsf(b), fabsf(l) / asp, fabsf(r) / asp }; for (int k = 0; k < 4; k++) if (v[k] > m) m = v[k];
                if (fabsf(l) > mlr) mlr = fabsf(l); if (fabsf(r) > mlr) mlr = fabsf(r); if (fabsf(t) > mtb) mtb = fabsf(t); if (fabsf(b) > mtb) mtb = fabsf(b); }
            if (mtb > 0.2f && mlr > 0.2f) { float la = mlr / mtb; if (la < 1.1f) la = 1.1f; if (la > 1.69f) la = 1.69f; g_lens_asp = la;   /* v50 */
                logf_("lens: the headset's view is %.4f wide per tall (tangents %.3f x %.3f, both eyes together); the game's lens %s", la, 2.f * mlr, 2.f * mtb, g_lens ? "gets this shape" : "keeps its own shape (lens shelved)"); }
            if (m > 0.2f) { float deg = 2.f * atanf(m) * 57.29578f; if (deg > 125.f) deg = 125.f; if (deg < 60.f) deg = 60.f; g_lockfov_full = deg;
                float dos = deg + 2.f * (float)g_overscan; if (dos > 125.f) dos = 125.f; g_lockfov = dos;
                logf_("FOV lock: %.1f deg tall (the headset's %.1f plus %ld deg each side for edge fill; picture %.3f wide per tall) (%s; numpad 7 switches)", dos, deg, g_overscan, asp, g_fovlock ? "ON" : "off"); }
        }
        if (d[12] && !down[12]) { g_vr_want = !g_vr_want; logf_("key +: VR %s", g_vr_want ? "START (connecting to SteamVR)" : "STOP (game runs flat)"); }
        if (d[14] && !down[14]) { g_zoom_on = !g_zoom_on; logf_("key .: zoom (binoculars, phone camera, scopes) %s", g_zoom_on ? "ON" : "off (always the full headset view)"); }
        if (d[13] && !down[13]) { char tmp[64]; { LONG h = g_hud; g_hud = h == 4 ? 6 : h == 6 ? 0 : h == 0 ? 5 : h == 5 ? 1 : h + 1; } logf_("key -: HUD layer %s", hud_name(g_hud, tmp)); }   /* v44: was the AER eye swap (AER is parked) */
        for (int i = 0; i < 15; i++) down[i] = d[i];
        {   static LONG sv[16]; static int have; int ch = 0;   /* v60: keep the choices when one changed */
            for (int i = 0; i < N_SAVED; i++) { LONG v = *g_saved[i].v; if (have && v != sv[i]) ch = 1; sv[i] = v; }
            (void)ch; have = 1; }   /* v60: settings_save() is not called: nothing is kept between starts */
        if (now - lastlog >= 5000) {
            log_cam_callers();
            {   static LONG64 lpc, lpo, lp9; LONG64 pc = g_persp_calls, po = g_persp_over, p9 = g_persp_169;   /* v50 */
                if (g_persp_tramp && pc != lpc && g_base) { uint8_t *va = g_base + 0xa94bbb0u; char vb[200]; int vn = 0; vb[0] = 0;
                    for (int k = 0; k < 4; k++) { uint8_t *v = va + k * 0x730; vn += snprintf(vb + vn, sizeof vb - vn, " %d: fov %.1f shape %.3f (tan %.3f x %.3f)", k, *(float *)(v + 0x6d8), *(float *)(v + 0x6dc), *(float *)(v + 0x6f0), *(float *)(v + 0x6f4)); }
                    logf_("lens last 5 s: %s; %lld perspective calls, %lld of them for a 16:9 view, %lld given the headset's shape %.4f; scene pictures are read as %.4f wide per tall; the game's viewports now:%s",
                          g_lens ? "HEADSET SHAPE" : "the game's own shape", pc - lpc, p9 - lp9, po - lpo, g_lens_asp, g_scene_asp > 1.05f ? g_scene_asp : (O.bh ? (float)O.bw / (float)O.bh : 0.f), vb); }
                lpc = pc; lpo = po; lp9 = p9; }
            ngx_hook_try();   /* v35 */
            { static LONG64 lc, li, lo2, lsg, lst, lnr, lsk, llost, lnd, lnores; LONG64 c = DC.caps, i = DC.inside, o2 = DC.outside, sg = DC.sigs, st = DC.stpass, nr = DC.notready, sk = DC.skipped, ls = DC.lost, nd = DC.nodepth, nr2 = DC.nores;
              static double lms; static LONG64 lmn; double ms = O.stms; LONG64 mn = O.stn;
              if (c != lc || o2 != lo2 || nr != lnr || nd != lnd || i != li)
                  logf_("3D depth last 5 s: GPU %.2f ms per 3D picture (both eyes); %lld depth copies (DLSS calls inside the upscaler call %lld, outside %lld), %lld lists signalled after running (on %s), %lld pictures drawn in 3D, %lld pictures with their depth not run yet, %lld without depth, %lld copies skipped (slots busy), %lld lists never seen run, %lld frames without the depth resource; near %.3f far %.0f; %s, strength %.0f%%; depth copy size %ux%u (changed %lld times since the start), %lld pictures in all whose newest depth copy was too old to use",
                        mn > lmn ? (ms - lms) / (double)(mn - lmn) : 0.0, c - lc, i - li, o2 - lo2, sg - lsg, !DC.lastq ? "no queue yet" : DC.lastq == O.q ? "the present's queue" : "another queue", st - lst, nr - lnr, nd - lnd, sk - lsk, ls - llost, nr2 - lnores,
                        g_ffx_near, g_ffx_far, g_st_mode == 3 ? "AER" : g_st_mode == 1 ? "3D" : g_st_mode == 2 ? "depth picture" : "mono", g_st_strs[g_st_str % 6] * 100.f, DC.w, DC.h, DC.resizes, DC.stale);
              { static LONG64 lfn, lwd; LONG64 fn = g_fill_n, wd = DC.wides;   /* v65 */
                if (c != lc) logf_("edge fill last 5 s: %s; %lld eye pictures drawn with the new fill, %lld of %lld depth copies widened (%s); the upscaler's jitter now %.3f,%.3f render pixels",
                    g_fill ? "NEW" : "OLD (F11)", fn - lfn, wd - lwd, c - lc, DC.pso2 ? "widening copy ready" : "no widening copy on this PC", g_ffx_jit[0], g_ffx_jit[1]);
                lfn = fn; lwd = wd; }
              { static LONG64 lmr, lng, lbg; LONG64 mr = MR.n, ng = MR.noguide, bg = MR.badguide;   /* v67 */
                if (c != lc) logf_("mirrors last 5 s: %s; %lld of %lld depth copies made with the mirror test (without: %lld where the upscaler's call had no roughness / specular / albedo, %lld where they had another size or format)%s%s",
                    g_mir ? "WINDOWS" : "FLAT (F12)", mr - lmr, c - lc, ng - lng, bg - lbg, MR.ready ? "" : "; no mirror shader on this PC", g_fill ? "" : "; off with the old edge fill (F11)");
                lmr = mr; lng = ng; lbg = bg; }
              { static LONG64 lsf, lss, lsd, lau, lae; LONG64 sf = g_sense_feeds, ss = g_sense_states, sd = g_hm_draws;   /* v68 */
                if (c != lc) logf_("Sense controllers last 5 s: %s; controller states read %lld times, gamepad fed %lld times (%s), hand markers drawn in %lld headset pictures (%s); left = SteamVR device %ld, right = %ld; buttons read %s (%lld updates, %lld failed)",
                    g_sense ? "ON" : "OFF (Ctrl+F11)", ss - lss, sf - lsf, SP.state == 1 ? "virtual pad ready" : SP.state < 0 ? "NO virtual pad" : "virtual pad not made yet", sd - lsd,
                    g_hm_pso ? (g_hm_on ? "on" : "off, Shift+F11") : "no marker shader", (long)g_hand_idx[0], (long)g_hand_idx[1],
                    AI.state == 1 ? "through SteamVR's action system (every button)" : "the v68 way (no Options, Create, PS buttons)", (long long)(g_ai_updates - lau), (long long)(g_ai_errors - lae));
                lsf = sf; lss = ss; lsd = sd; lau = g_ai_updates; lae = g_ai_errors; }
              lms = ms; lmn = mn; lc = c; li = i; lo2 = o2; lsg = sg; lst = st; lnr = nr; lsk = sk; llost = ls; lnd = nd; lnores = nr2; }
            {   /* v44 HUD layer */
              static LONG64 lc, lsg, ldr, lnr, lno, lsk, llo, lod, lstl, lru; LONG64 ru = UL.reused, c = UL.caps, sg = UL.sigs, dr = UL.drawn, nr = UL.notready, no = UL.none, sk = UL.skipped, lo = UL.lost, od = UL.odd, stl = UL.stale; char tmp[64];
              static int nq; if (c != lc || dr != ldr || no != lno || (O.ok && (!O.hudok || !UL.res) && g_hud && nq++ % 6 == 0))
                  logf_("HUD layer last 5 s: %s; %s; %lld layer copies, %lld lists signalled after running, %lld pictures drawn with the HUD taken out and put back flat (%lld more with the HUD of the picture before), %lld pictures whose copy was not run yet, %lld pictures without a copy, %lld copies too old, %lld copies skipped (slots busy), %lld lists never seen run, %lld odd barriers",
                        hud_name(g_hud, tmp), !O.hudok ? "NOT READY (the HUD stays in the game picture)" : !UL.res ? "the game's UI layer not found yet" : "the game's UI layer found", c - lc, sg - lsg, dr - ldr, ru - lru, nr - lnr, no - lno, stl - lstl, sk - lsk, lo - llo, od - lod);
              lru = ru; lc = c; lsg = sg; ldr = dr; lnr = nr; lno = no; lsk = sk; llo = lo; lod = od; lstl = stl; }
            {   /* v62: the UI plane way (Vodka's taller picture modes) */
              static LONG64 lps, lpc, lpv, lpb; LONG64 ps = UL.plsrv, pc = UL.plcaps, pv = UL.plveto, pb = UL.plbad;
              if (ps != lps || pc != lpc || pv != lpv || pb != lpb)
                  logf_("HUD layer, UI plane last 5 s: %ld display planes noted so far; Vodka made a view of one %lld times; %lld copies of the UI plane taken at its presents; %lld left alone (looked like a game picture), %lld left alone (wrong size or format)",
                        (long)UL.nplane, ps - lps, pc - lpc, pv - lpv, pb - lpb);
              lps = ps; lpc = pc; lpv = pv; lpb = pb; }
            {   /* v37 AER */
              static LONG64 ln0, ln1, ltw, lne, lmo, lpo, lpf, lpb, lpm, ls0, ls1, lfn; static double lfs;
              LONG64 n0 = O.aernew[0], n1 = O.aernew[1], tw = O.aertwice, ne = O.aernoeye, mo = O.aermono, po = g_aer_posok, pf = g_aer_posfix, pb = g_aer_posbad, pm = g_aer_posmm, s0 = g_aer_set[0], s1 = g_aer_set[1], fn = g_aer_fbn;
              double fs = g_aer_fbs; LONG64 pc = (po - lpo) + (pf - lpf) + (pb - lpb);
              if (g_st_mode == 3 || n0 != ln0 || n1 != ln1 || s0 != ls0)
                  logf_("AER last 5 s: camera moved to the left/right eye %lld/%lld times (%.1f mm each side%s); pictures into the left/right eye %lld/%lld, same eye twice in a row %lld, without an eye (skipped) %lld, one picture for both eyes (menu, zoom, no pose) %lld; eye checked against the drawn camera's position %lld times: exact %lld, corrected %lld, unconfirmed %lld (avg %.1f mm off); the game's camera follows our shift x%.2f (0 = not at all)",
                        s0 - ls0, s1 - ls1, (double)(g_eye_off[1][0] - g_eye_off[0][0]) * 500.0 * (double)g_st_strs[g_st_str % 6], g_aer_swap ? ", eyes SWAPPED" : "", n0 - ln0, n1 - ln1, tw - ltw, ne - lne, mo - lmo,
                        pc, po - lpo, pf - lpf, pb - lpb, pc ? (double)(pm - lpm) / 10.0 / (double)pc : 0.0, fn > lfn ? (fs - lfs) / (double)(fn - lfn) : 0.0);
              ln0 = n0; ln1 = n1; ltw = tw; lne = ne; lmo = mo; lpo = po; lpf = pf; lpb = pb; lpm = pm; ls0 = s0; ls1 = s1; lfn = fn; lfs = fs; }
            LONG64 m = g_cam_main, o = g_cam_other, c = g_cam_changed, ps = g_pub_sets, pt = g_pub_turned;
            static LONG64 lps, lpt;
            if (m != lm || c != lc || ps != lps) logf_("last 5 s: viewport main %lld other %lld turned %lld | published frame sets %lld turned %lld (mode %s, keys yaw %.0f pitch %.0f, head %s yaw %.0f pitch %.0f roll %.0f, auto %s)",
                m - lm, o - lo, c - lc, ps - lps, pt - lpt, g_early ? "early" : "late", g_yaw, g_pitch,
                !g_head_on ? "off" : g_head_ok ? "on" : "no pose", g_head_yaw, g_head_pitch, g_head_roll, g_sweep ? "on" : "off");
            { static LONG64 lsub, lerr, lpm, lpx, lcp, lsk, lrn, lpe; LONG64 sb = O.submits, er = O.errs, pm = g_pose_matched, px = g_pose_missed, cp = O.copies, sk = O.skips, rn = O.renders, pe = g_pose_err_mdeg;
              if (sb != lsub || er != lerr || cp != lcp) logf_("headset output last 5 s: %lld pictures copied (%lld skipped), %lld drawn for the headset, %lld eye submits, %lld errors; frame pose matched %lld (avg %.2f deg off), unmatched %lld",
                  cp - lcp, sk - lsk, rn - lrn, sb - lsub, er - lerr, pm - lpm, pm - lpm ? (double)(pe - lpe) / 1000.0 / (double)(pm - lpm) : 0.0, px - lpx);
              { static LONG64 lb[4], lbusy, lwe; LONG64 b0 = g_ffx_between[0], b1 = g_ffx_between[1], b2 = g_ffx_between[2], b3 = g_ffx_between[3];
                { LONG64 pres = (b0 - lb[0]) + (b1 - lb[1]) + (b2 - lb[2]) + (b3 - lb[3]), fr1 = (b1 - lb[1]) + 2 * (b2 - lb[2]) + 3 * (b3 - lb[3]);
                  static int fgw; if (fr1 > 20 && pres > fr1 * 3 / 2 && fgw++ % 12 == 0) logf_("WARNING: %lld presents for %lld game frames: frame generation looks ON. Generated frames carry no head pose and shake in the headset: turn frame generation off (F10) for VR.", pres, fr1); }
                { static LONG64 lls, lln; LONG64 ls = g_lag_sum_us, ln = g_lag_n;
                  if (ln > lln) logf_("headset timing: upscaler call to present %.1f ms on average", (double)(ls - lls) / 1000.0 / (double)(ln - lln)); lls = ls; lln = ln; }
                if (cp != lcp) logf_("headset timing last 5 s: presents with 0/1/2/3+ game frames since the last: %lld/%lld/%lld/%lld; upscaler thread %lu, present thread %lu; copies skipped (headset still reading) %lld; SteamVR wait errors %lld; pose pick %ld; both sets matched with frame gaps 0/1/2/3+: %lld/%lld/%lld/%lld, one set only %lld; jitter found in set 0/1/none %lld/%lld/%lld (the older %lld, the newer %lld)",
                    b0 - lb[0], b1 - lb[1], b2 - lb[2], b3 - lb[3], g_ffx_tid, g_present_tid, O.busy - lbusy, O.waiterr - lwe, g_pick,
                    g_pick_gap[0], g_pick_gap[1], g_pick_gap[2], g_pick_gap[3], g_pick_one, g_jit_hit[0], g_jit_hit[1], g_jit_none, g_jit_older, g_jit_newer);
                lb[0] = b0; lb[1] = b1; lb[2] = b2; lb[3] = b3; lbusy = O.busy; lwe = O.waiterr; }
              { static LONG64 lra, lba, lcu, lsj, lsl; static double las; LONG64 ra = O.reaims, ba = O.bigaim, cu = g_cont_used, sj = g_seq_jump, sl = g_hitch_slow; double as = O.aimsum;
                if (cp != lcp) logf_("edge fill last 5 s: %s, FOV lock %.1f deg; %lld re-aims, head vs picture %.2f deg on average, %.1f at most, %lld over 12 deg | pose order: %lld taken in order, %lld steps out of order | game frames over 60 ms: %lld",
                    g_edgefill ? "ON" : "off", g_fovlock ? g_lockfov : 0.f, ra - lra, ra - lra ? (as - las) / (double)(ra - lra) : 0.0, O.aimmax, ba - lba, cu - lcu, sj - lsj, sl - lsl);
                { static LONG64 lpn; static double lpr; LONG64 pn = O.predn; double pr = O.predres;
                  if (cp != lcp) logf_("head prediction: %s, %.0f ms (learned; %lld turn samples, %.1f ms left over on average)", g_pred_on ? "ON" : "off", g_pred_s * 1000.f, pn - lpn, pn - lpn ? (pr - lpr) * 1000.0 / (double)(pn - lpn) : 0.0);
                  lpn = pn; lpr = pr; }
                { static LONG64 llc, llf; LONG64 lc2 = g_look_calls, lf = g_look_frames;
                  if (cp != lcp) { static LONG64 lcc[3][2]; LONG64 cc[3][2]; for (int a = 0; a < 3; a++) for (int b = 0; b < 2; b++) { cc[a][b] = g_cc[a][b]; }
                    logf_("look calls last 5 s by camera type (first/third person): A %lld/%lld, B %lld/%lld, unknown %lld/%lld; now %s person, near %.3f",
                      cc[0][0] - lcc[0][0], cc[0][1] - lcc[0][1], cc[1][0] - lcc[1][0], cc[1][1] - lcc[1][1], cc[2][0] - lcc[2][0], cc[2][1] - lcc[2][1], g_fp ? "first" : "third", (double)g_cam_near);
                    memcpy(lcc, cc, sizeof lcc); }
                  if (cp != lcp && g_ad_n) { double n = (double)g_ad_n;
                      logf_("aim vs picture centre last 5 s: left/right %.2f deg avg (signed %+.2f), up/down %.2f deg avg (signed %+.2f, picture above aim = +), %.1f at most; game pitch %.1f vs picture %.1f avg; %lld frames",
                            g_ad_y / n, g_ad_ys / n, g_ad_p / n, g_ad_ps / n, g_ad_max, g_ad_gp / n, g_ad_hp / n, g_ad_n);
                      g_ad_y = g_ad_p = g_ad_ys = g_ad_ps = g_ad_max = g_ad_gp = g_ad_hp = 0; g_ad_n = 0; }
                  if (cp != lcp && g_cw_n) { double n = (double)g_cw_n;
                      logf_("weapon in the vehicle last 5 s: %lld frames head-aimed; the game's camera vs the picture's centre: left/right %.2f deg avg, up/down %.2f deg avg, %.1f at most (small = the gun follows the head); head turn put in %.1f deg in all, the game's heading went %.1f deg differently (the vehicle's own turning counts too); pitch response %.2f", g_cw_n, g_cw_y / n, g_cw_p / n, g_cw_max, g_cw_in, g_cw_ms, (double)g_pkw);
                      g_cw_y = g_cw_p = g_cw_max = g_cw_in = g_cw_ms = 0; g_cw_n = 0; }
                  if (cp != lcp) logf_("head aiming: %s, look input calls %lld, frames with head turn put in %lld, head yaw put in so far %.1f deg (lag %ld)", g_headaim == 1 ? (g_fp ? "first person only (active)" : g_cabw ? "first person only (active: weapon out in the vehicle)" : "first person only (third person now: off)") : g_headaim == 2 ? "every camera" : "off", lc2 - llc, lf - llf, (double)g_aim_S, g_aim_lag);
                  llc = lc2; llf = lf; }
                { static LONG64 lcn, lln, lsl2; static double lps, lss, lus, lls2; LONG64 cn = g_cab_n, ln = g_lean_n, sl2 = g_lean_slides; double ps = g_cab_ps, ss = g_cab_ss, us = g_cab_us, ls2 = g_lean_s;   /* v45 */
                  if (cp != lcp && cn != lcn) logf_("cab lock last 5 s: %lld frames locked; game pitch %.2f deg off level on average, stick up/down taken out %.2f deg a frame, look input put in %.2f deg a frame (response %.2f)",
                      cn - lcn, (ps - lps) / (double)(cn - lcn), (ss - lss) / (double)(cn - lcn), (us - lus) / (double)(cn - lcn), (double)g_pkc);
                  if (cp != lcp) logf_("leaning last 5 s: %s; now %s (cab view %s, weapon out %s, aiming %s, phone up %s, %s person); %lld frames with the camera moved, %.1f cm on average, %.1f cm at most; centre slid along on %lld frames (leash %.0f cm)",
                      lean_name(g_lean), g_lean_w > 0.99f ? "ACTIVE" : g_lean_w > 0.f ? "gliding" : "not active", g_cab ? "YES" : "no", g_weap ? "YES" : "no", g_aimcam ? "YES" : "no", g_phone ? "YES" : "no", g_fp ? "first" : "third",
                      ln - lln, ln - lln ? (ls2 - lls2) * 100.0 / (double)(ln - lln) : 0.0, (double)g_lean_max * 100.0, sl2 - lsl2, (double)g_lean_leash * 100.0);
                  { static LONG64 lsn, lhn; LONG64 sn = g_sights_n, hn = g_hipaim_n;   /* v54 */
                    if (cp != lcp && (sn != lsn || hn != lhn)) logf_("aiming last 5 s: %lld frames in hip aim (leaning every way), %lld frames down the sights (in and out only); the game's own view now %.1f deg; the headset's view is kept while aiming (no zoom, 3D stays)", hn - lhn, sn - lsn, (double)g_gfov_raw);
                    lsn = sn; lhn = hn; }
                  { static LONG64 ldn; LONG64 dn = g_dom_n; LONG de = g_domeye;
                    if (cp != lcp && dn != ldn) logf_("sights eye last 5 s: %s; %lld 3D pictures made with the aiming eye on the game's own picture (aiming on foot now: %s)", de == 1 ? "right eye" : de == 2 ? "left eye" : "off", dn - ldn, g_aimcam ? "YES" : "no");
                    ldn = dn; }
                  g_lean_max = 0.f; lcn = cn; lln = ln; lsl2 = sl2; lps = ps; lss = ss; lus = us; lls2 = ls2; }
                O.aimmax = 0.f; lra = ra; lba = ba; lcu = cu; lsj = sj; lsl = sl; las = as; }
              lsub = sb; lerr = er; lpm = pm; lpx = px; lcp = cp; lsk = sk; lrn = rn; lpe = pe;
              if (pm > 200) { static int once; if (!once++) logf_("pose match: rows that matched so far (+0xc0, -0xc0, +0xd0, -0xd0, +0xe0, -0xe0): %lld %lld %lld %lld %lld %lld",
                  g_pose_row[0], g_pose_row[1], g_pose_row[2], g_pose_row[3], g_pose_row[4], g_pose_row[5]); } }
            { static int n; if (n++ % 6 == 0) g_pubsnap = 1; }   /* the camera frame block every 30 s */
            if (g_early && m - lm > 20 && ps - lps == 0) { g_early = 0; logf_("the published frame isn't set through the setter: falling back to LATE mode (drawn view only)"); }
            lm = m; lo = o; lc = c; lps = ps; lpt = pt; lastlog = now;
        }
    }
    return 0;
}
/* v55: INTRO SKIP. The game plays its start-up movies with its own Bink DLL (the Vodka runtime has no skip of its own;
   LarpCity has one). The game's import slots for four Bink calls are pointed at the functions below. A movie that is
   opened before the first upscaler call (= before the world is drawn: the logos at start-up) and that the game has told
   Bink not to loop is sent to its last frame the first time the game asks for its next frame, with BinkGoto(frame, 0),
   the call the game's own seek uses at the same place (fn 0x2ef0e0). The game then decodes that frame itself and its own
   end test (last frame decoded >= frame count) ends the movie. Looping movies and every movie opened later are untouched.
   Off switch: a file vrprobe-intro.txt beside the DLL that starts with "off". */
#define RVA_IAT_BINKCLOSE 0x67941c0u
#define RVA_IAT_BINKGOTO  0x6794200u
#define RVA_IAT_BINKNEXT  0x6794208u
#define RVA_IAT_BINKOPEN  0x6794210u
#define RVA_IAT_BINKLOOP  0x6794250u
typedef void *(*bink_open_t)(void *name, void *opt, uint32_t flags);
typedef intptr_t (*bink_h_t)(void *h);
typedef intptr_t (*bink_loop_t)(void *h, intptr_t on);
typedef void (*bink_goto_t)(void *h, uint32_t frame, int32_t flags);
static bink_open_t g_bk_open; static bink_h_t g_bk_next, g_bk_close; static bink_loop_t g_bk_loop;
static void *volatile *g_bk_goto_slot;
static CRITICAL_SECTION g_bkcs;
static struct bk { void *h; int boot, loop, done; uint32_t opened; char name[48], path[96]; } g_bk[16];
static volatile LONG g_bk_lines, g_bk_skips;
static void bk_str(char *dst, int cap, const void *p) {   /* a printable string at p, or nothing */
    dst[0] = 0; int n = cap - 1; const char *s = (const char *)p;
    while (n > 0 && !readable(s, (size_t)n + 1)) n /= 2;
    int i = 0; for (; i < n && s[i] >= 0x20 && s[i] < 0x7f; i++) dst[i] = s[i];
    dst[i] = 0; if (i < n && s[i] != 0) dst[0] = 0;       /* stopped on a byte that is not text: not a string */
}
static struct bk *bk_find(void *h, int add) {             /* call with g_bkcs held */
    struct bk *fr = 0, *old = &g_bk[0];
    for (int i = 0; i < 16; i++) { if (g_bk[i].h == h) return &g_bk[i]; if (!g_bk[i].h && !fr) fr = &g_bk[i]; if (g_bk[i].opened < old->opened) old = &g_bk[i]; }
    if (!add) return 0;
    if (!fr) fr = old;
    memset(fr, 0, sizeof *fr); fr->h = h; fr->loop = -1; fr->boot = g_calls == 0; fr->opened = GetTickCount();
    return fr;
}
static void *hk_bink_open(void *name, void *opt, uint32_t flags) {
    void *h = g_bk_open(name, opt, flags);
    if (!h) return h;
    char nm[48], pa[96]; nm[0] = pa[0] = 0;
    if (!(flags & 0x04000000u) && readable(name, 0x18)) {   /* not "from memory": the game passes { name, .., path, .. } */
        void *a = *(void **)name, *b = *(void **)((uint8_t *)name + 0x10);
        if (a) bk_str(nm, sizeof nm, a);
        if (b) bk_str(pa, sizeof pa, b);
        if (!nm[0] && !pa[0]) bk_str(pa, sizeof pa, name);
    }
    EnterCriticalSection(&g_bkcs);
    struct bk *e = bk_find(h, 1); int boot = e->boot; memcpy(e->name, nm, sizeof nm); memcpy(e->path, pa, sizeof pa);
    LeaveCriticalSection(&g_bkcs);
    if (readable(h, 0x1c) && InterlockedIncrement(&g_bk_lines) <= 300) { uint32_t *b = (uint32_t *)h;
        logf_("movie opened: %p name '%s' path '%s'%s, %ux%u, %u frames, %.2f per second, open flags 0x%x; before the world is drawn: %s",
            h, nm, pa, (flags & 0x04000000u) ? " (from memory)" : "", b[0], b[1], b[2], b[6] ? (double)b[5] / b[6] : 0.0, flags, boot ? "YES" : "no"); }
    return h;
}
static intptr_t hk_bink_loop(void *h, intptr_t on) {
    EnterCriticalSection(&g_bkcs);
    struct bk *e = bk_find(h, 1); e->loop = (on & 0xff) != 0;
    LeaveCriticalSection(&g_bkcs);
    return g_bk_loop(h, on);
}
static intptr_t hk_bink_next(void *h) {
    int go = 0; char nm[48]; nm[0] = 0;
    EnterCriticalSection(&g_bkcs);
    struct bk *e = bk_find(h, 1);
    if (e->boot && e->loop == 0 && !e->done && g_calls == 0) { e->done = 1; go = 1; memcpy(nm, e->name, sizeof nm); }
    LeaveCriticalSection(&g_bkcs);
    if (go && readable(h, 0x1c)) {
        uint32_t *b = (uint32_t *)h, frames = b[2], last = b[4] == 0xffffffffu ? 0 : b[4];
        bink_goto_t gt = (bink_goto_t)*g_bk_goto_slot;
        if (frames >= 3 && frames < 1000000u && last + 1 < frames && is_exec((void *)gt)) {
            LARGE_INTEGER q0, q1, qf; QueryPerformanceCounter(&q0);
            gt(h, frames, 0);
            QueryPerformanceCounter(&q1); QueryPerformanceFrequency(&qf);
            InterlockedIncrement(&g_bk_skips);
            logf_("intro skip: movie %p '%s' sent from frame %u to its last frame %u (%.1f s of movie skipped; the jump took %.0f ms); the game decodes that frame and ends the movie itself",
                h, nm, last, frames, b[5] ? (double)(frames - last) * b[6] / b[5] : 0.0, (double)(q1.QuadPart - q0.QuadPart) * 1000.0 / (double)qf.QuadPart);
            return 0;
        }
        EnterCriticalSection(&g_bkcs); { struct bk *e2 = bk_find(h, 0); if (e2) e2->done = 2; } LeaveCriticalSection(&g_bkcs);
        logf_("intro skip: movie %p '%s' left alone (%u frames, at frame %u)", h, nm, frames, last);
    }
    return g_bk_next(h);
}
static intptr_t hk_bink_close(void *h) {
    int had = 0, boot = 0, loop = -1, done = 0; uint32_t ms = 0, fr = 0, lf = 0;
    if (readable(h, 0x1c)) { fr = ((uint32_t *)h)[2]; lf = ((uint32_t *)h)[4]; }
    EnterCriticalSection(&g_bkcs);
    struct bk *e = bk_find(h, 0);
    if (e) { had = 1; boot = e->boot; loop = e->loop; done = e->done; ms = GetTickCount() - e->opened; e->h = 0; }
    LeaveCriticalSection(&g_bkcs);
    if (had && InterlockedIncrement(&g_bk_lines) <= 300)
        logf_("movie closed: %p after %.1f s, last frame decoded %d of %u; looping: %s; opened before the world was drawn: %s; skipped: %s",
            h, ms / 1000.0, (int)lf, fr, loop < 0 ? "never told" : loop ? "yes" : "no", boot ? "YES" : "no", done == 1 ? "YES" : "no");
    return g_bk_close(h);
}
static int bk_swap(uint32_t rva, void *hook, void **orig, const char *what) {
    void **slot = (void **)(g_base + rva); DWORD op, tmp;
    void *f = readable(slot, 8) ? *slot : 0;
    if (!is_exec(f) || ((uint8_t *)f >= g_base && (uint8_t *)f < g_base + EXE_SIZE)) { logf_("intro skip: the game's import of %s is not filled in (%p): not hooked", what, f); return 0; }
    *orig = f;
    if (!VirtualProtect(slot, 8, PAGE_READWRITE, &op)) { logf_("intro skip: the import slot of %s can't be written (error %lu): not hooked", what, GetLastError()); return 0; }
    InterlockedExchangePointer((void *volatile *)slot, hook);
    VirtualProtect(slot, 8, op, &tmp);
    return 1;
}
static void intro_hooks(void) {
    char path[MAX_PATH], buf[16]; DWORD got = 0; buf[0] = 0;
    strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-intro.txt");
    HANDLE f = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, 0, OPEN_EXISTING, 0, 0);
    if (f != INVALID_HANDLE_VALUE) { if (!ReadFile(f, buf, 15, &got, 0)) got = 0; buf[got] = 0; CloseHandle(f); }
    if ((buf[0] | 0x20) == 'o' && (buf[1] | 0x20) == 'f' && (buf[2] | 0x20) == 'f') { logf_("intro skip: OFF (vrprobe-intro.txt says off): the game's movies are not touched"); return; }
    InitializeCriticalSection(&g_bkcs);
    void **gs = (void **)(g_base + RVA_IAT_BINKGOTO); void *g = readable(gs, 8) ? *gs : 0;
    if (!is_exec(g) || ((uint8_t *)g >= g_base && (uint8_t *)g < g_base + EXE_SIZE)) { logf_("intro skip: the game's import of BinkGoto is not filled in (%p): nothing hooked", g); return; }
    g_bk_goto_slot = (void *volatile *)gs;
    /* originals are stored before each slot is changed; a hook that is not in simply leaves its call to the game's own */
    int n = 0;
    n += bk_swap(RVA_IAT_BINKCLOSE, (void *)hk_bink_close, (void **)&g_bk_close, "BinkClose");
    n += bk_swap(RVA_IAT_BINKLOOP, (void *)hk_bink_loop, (void **)&g_bk_loop, "BinkSetWillLoop");
    n += bk_swap(RVA_IAT_BINKOPEN, (void *)hk_bink_open, (void **)&g_bk_open, "BinkOpenWithOptions");
    n += bk_swap(RVA_IAT_BINKNEXT, (void *)hk_bink_next, (void **)&g_bk_next, "BinkNextFrame");
    logf_("intro skip: ON, %d of 4 of the game's Bink calls hooked (BinkGoto at %p, NextFrame %p, Open %p, SetWillLoop %p, Close %p); movies opened before the world is drawn that don't loop are sent to their last frame (a file vrprobe-intro.txt holding off turns this off)",
        n, g, (void *)g_bk_next, (void *)g_bk_open, (void *)g_bk_loop, (void *)g_bk_close);
}
/* v56: PHONE BLACK-OUT. The game has one screen fader (state at +0x98c1420, render-thread copy at +0x98c1448). Every fade goes
   through Fade(ms, isFadeIn, colour*, hold, slot, ease) at +0x3238bb0; the engine's own plain black fades come in through two
   small wrappers (+0x3ddc280 fade-out(ms, hold), +0x5b6da90 fade-in(ms)). When the phone comes up the game (fn +0xddd230, call
   at +0xddd2f5) asks for a 0 ms black fade-out with hold while its phone camera takes over, and for a 0 ms fade-in right after.
   Nothing of that logic is touched: the three functions are only watched (who asks, how long), and the render-thread function
   that draws the fade (+0x689350) is replaced by ours, which leaves the black quad out while a fade marked "hidden" is running
   (the 3-frame history reset the game does next to the draw is kept). Limits: a hide ends when the game's fade ends, or after
   3 s at the latest; a fade that starts while the screen is already fading or black is never hidden.
   File vrprobe-fade.txt beside the DLL: "off" = nothing hidden; "short" = every plain black engine fade of 700 ms or less;
   any 0x.. numbers in it = more callers (return addresses, game rvas) to hide. Default: the phone's hold only. */
#define RVA_FADE        0x3238bb0u
#define RVA_FADEOUT_S   0x3ddc280u
#define RVA_FADEIN_S    0x5b6da90u
#define RVA_FADE_DRAW   0x689350u
#define RVA_FADE_QUAD   0x5975410u
#define RVA_FADE_RESET  0x5b7d8f0u
#define RVA_FADER_ULVL  0x98c143cu   /* update thread: level, flags (bit 0 fading, bit 1 hold) */
#define RVA_FADER_UFLG  0x98c1444u
#define RVA_FADER_RLVL  0x98c144cu   /* render thread copy */
#define RVA_FADER_RFLG  0x98c1454u
#define RVA_PHONE_RET   0xddd2fau    /* return address of the phone's fade-out call */
typedef void (*fade_fn)(int ms, uint8_t is_in, uint32_t *colour, uint8_t hold, int slot, int ease);
typedef void (*fadeout_s_fn)(int ms, uint8_t hold);
typedef void (*fadein_s_fn)(int ms);
static fade_fn volatile g_fade_tramp; static fadeout_s_fn volatile g_fadeout_s_tramp; static fadein_s_fn volatile g_fadein_s_tramp;
static void *volatile g_fade_draw_unused;
static volatile DWORD g_ftag_tid; static volatile uintptr_t g_ftag_caller;   /* a plain wrapper is running on this thread, called from there */
static volatile LONG g_fh_state;      /* 0 shown, 1 hide asked (the render thread has not seen the fade yet), 2 hiding */
static volatile DWORD g_fh_tick;      /* when the hide was asked */
static volatile LONG g_fh_frames, g_fh_hides, g_fh_limit, g_fade_lines;
static volatile LONG g_fade_mode = 1; /* 0 off, 1 listed callers (the phone), 2 every short plain engine fade */
static uint32_t g_fade_extra[16]; static int g_fade_nextra;
static int fade_listed(uint32_t rva) {
    if (rva == RVA_PHONE_RET) return 1;
    for (int i = 0; i < g_fade_nextra; i++) if (g_fade_extra[i] == rva) return 1;
    return 0;
}
static void hk_fade(int ms, uint8_t is_in, uint32_t *colour, uint8_t hold, int slot, int ease) {
    uintptr_t ret = (uintptr_t)__builtin_return_address(0), base = (uintptr_t)g_base;
    int plain = g_ftag_tid == GetCurrentThreadId() && g_ftag_caller;
    uintptr_t caller = plain ? g_ftag_caller : ret;
    uint32_t rva = (caller >= base && caller < base + EXE_SIZE) ? (uint32_t)(caller - base) : 0;
    uint8_t ufl = *(volatile uint8_t *)(g_base + RVA_FADER_UFLG); float ulvl = *(volatile float *)(g_base + RVA_FADER_ULVL);
    LONG st = g_fh_state, mode = g_fade_mode; int hide = 0; const char *why;
    if (is_in) why = "a fade back in";
    else if (!mode) why = "shown (hiding is off)";
    else if (!plain) why = "shown (not one of the engine's plain black fades)";
    else if ((ufl & 3) && !st) why = "shown (the screen was already fading or black)";
    else if (fade_listed(rva)) { hide = 1; why = rva == RVA_PHONE_RET ? "HIDDEN (the phone's black hold)" : "HIDDEN (caller listed in vrprobe-fade.txt)"; }
    else if (mode == 2 && ms <= 700) { hide = 1; why = "HIDDEN (plain engine fade of 700 ms or less, mode short)"; }
    else why = "shown (caller not on the list)";
    if (!is_in) {
        if (hide) { g_fh_tick = GetTickCount(); if (!st) { InterlockedIncrement(&g_fh_hides); InterlockedCompareExchange(&g_fh_state, 1, 0); } }
        else if (st) InterlockedExchange(&g_fh_state, 0);
    }
    if (InterlockedIncrement(&g_fade_lines) <= 600) {
        uint32_t col = (colour && readable(colour, 4)) ? *colour : 0;
        char chain[120]; chain[0] = 0;
        if (!plain) {                           /* who is behind the wrapper or the script command: the next return addresses up the stack */
            NT_TIB *tib = (NT_TIB *)NtCurrentTeb(); uintptr_t hi = (uintptr_t)tib->StackBase, lo = (uintptr_t)tib->StackLimit;
            uintptr_t sp = (uintptr_t)__builtin_frame_address(0); int o = 0, n = 0;
            if (sp >= lo && sp < hi)
                for (int i = 0; i < 96 && sp + i * 8 + 8 <= hi && n < 4; i++) {
                    uintptr_t v = ((uintptr_t *)sp)[i];
                    if (v != ret && in_text(v) && call_len_before(v)) { o += snprintf(chain + o, sizeof chain - o, " +0x%llx", (unsigned long long)(v - base)); n++; }
                }
        }
        logf_("fade: %s over %d ms%s, colour %08x, slot %d, ease %d, asked from game +0x%x%s%s%s: %s (fader before: level %.2f, flags %u; hide state %ld)",
            is_in ? "IN (black lifts)" : "OUT (to black)", ms, hold ? ", then held" : "", (unsigned)col, slot, ease, (unsigned)rva,
            plain ? " (plain black fade)" : "", chain[0] ? "; further up:" : "", chain, why, ulvl, (unsigned)ufl, (long)st);
    }
    g_fade_tramp(ms, is_in, colour, hold, slot, ease);
}
static void hk_fadeout_s(int ms, uint8_t hold) {
    g_ftag_caller = (uintptr_t)__builtin_return_address(0); g_ftag_tid = GetCurrentThreadId();
    g_fadeout_s_tramp(ms, hold);
    g_ftag_tid = 0;
}
static void hk_fadein_s(int ms) {
    g_ftag_caller = (uintptr_t)__builtin_return_address(0); g_ftag_tid = GetCurrentThreadId();
    g_fadein_s_tramp(ms);
    g_ftag_tid = 0;
}
/* render thread: stands in for the game's whole function at +0x689350 */
static void hk_fade_draw(void) {
    uint8_t fl = *(volatile uint8_t *)(g_base + RVA_FADER_RFLG);
    LONG st = g_fh_state; DWORD age = GetTickCount() - g_fh_tick;
    static DWORD first; static LONG frames0;
    if (!(fl & 3)) {
        if (st == 2 || (st == 1 && age > 500)) {
            if (InterlockedCompareExchange(&g_fh_state, 0, st) == st && InterlockedIncrement(&g_fade_lines) <= 600)
                logf_(st == 2 ? "fade: the game's fade ended; its black was left out of %ld pictures over %lu ms"
                              : "fade: a hide was asked but the game drew no fade within 500 ms (%ld pictures, %lu ms): nothing to hide",
                    (long)(g_fh_frames - frames0), st == 2 ? (unsigned long)(GetTickCount() - first) : (unsigned long)age);
        }
        return;
    }
    int hide = 0;
    if (st) {
        if (age > 3000) {
            if (InterlockedCompareExchange(&g_fh_state, 0, st) == st) { InterlockedIncrement(&g_fh_limit);
                logf_("fade: the game has kept its fade up for more than 3 s: shown again from here (left out of %ld pictures)", (long)(g_fh_frames - frames0)); }
        } else {
            if (st == 1 && InterlockedCompareExchange(&g_fh_state, 2, 1) == 1) { first = GetTickCount(); frames0 = g_fh_frames; }
            hide = 1;
        }
    }
    if (hide) InterlockedIncrement(&g_fh_frames);
    else ((void (*)(void))(g_base + RVA_FADE_QUAD))();
    if (*(volatile float *)(g_base + RVA_FADER_RLVL) > 0.f) ((void (*)(int))(g_base + RVA_FADE_RESET))(3);
}
static void reset_opts(void) {   /* v58 */
    char path[MAX_PATH], buf[16]; DWORD got = 0; buf[0] = 0;
    strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-reset.txt");
    HANDLE f = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, 0, OPEN_EXISTING, 0, 0);
    if (f != INVALID_HANDLE_VALUE) { if (!ReadFile(f, buf, 15, &got, 0)) got = 0; buf[got] = 0; CloseHandle(f); }
    if ((buf[0] | 0x20) == 'o' && (buf[1] | 0x20) == 'f' && (buf[2] | 0x20) == 'f') g_hold_reset = 0;
    logf_("camera cuts: the upscaler's start-over flag is %s (file vrprobe-reset.txt holding off passes it on; log line: camera cut)",
        g_hold_reset ? "HELD BACK at cuts, so the picture does not restart from black" : "passed on as the game sets it (vrprobe-reset.txt says off)");
}
static void cut_opts(void) {   /* v59 */
    char path[MAX_PATH], buf[32]; DWORD got = 0; buf[0] = 0;
    strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-cut.txt");
    HANDLE f = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, 0, OPEN_EXISTING, 0, 0);
    if (f != INVALID_HANDLE_VALUE) { if (!ReadFile(f, buf, 31, &got, 0)) got = 0; buf[got] = 0; CloseHandle(f); }
    const char *q = buf; while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
    if ((q[0] | 0x20) == 'o' && (q[1] | 0x20) == 'f' && (q[2] | 0x20) == 'f') g_cut_mode = 0;
    else if ((q[0] | 0x20) == 'a' && (q[1] | 0x20) == 'l' && (q[2] | 0x20) == 'l') g_cut_mode = 2;
    else if (*q >= '0' && *q <= '9') { float v = (float)atof(q); if (v >= 0.5f && v <= 100000.f) g_cut_limit = v; }
    if (g_cut_mode == 0) logf_("camera cut mark: left as the game sets it (vrprobe-cut.txt says off); log line: camera cut mark");
    else if (g_cut_mode == 2) logf_("camera cut mark: HIDDEN at every cut (vrprobe-cut.txt says all); log line: camera cut mark");
    else logf_("camera cut mark: HIDDEN from the game's own code when the camera moved less than %.0f m (phone, view change), so its lighting and picture history do not start over from black; real jumps keep their cut (file vrprobe-cut.txt: off, all, or a distance in metres; log line: camera cut mark)", g_cut_limit);
}
static void fade_hooks(void) {
    char path[MAX_PATH], buf[400]; DWORD got = 0; buf[0] = 0;
    strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-fade.txt");
    HANDLE f = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, 0, OPEN_EXISTING, 0, 0);
    if (f != INVALID_HANDLE_VALUE) { if (!ReadFile(f, buf, sizeof buf - 1, &got, 0)) got = 0; buf[got] = 0; CloseHandle(f); }
    const char *q = buf; while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
    if ((q[0] | 0x20) == 'o' && (q[1] | 0x20) == 'f' && (q[2] | 0x20) == 'f') g_fade_mode = 0;
    else if ((q[0] | 0x20) == 's' && (q[1] | 0x20) == 'h' && (q[2] | 0x20) == 'o') g_fade_mode = 2;
    for (const char *p = buf; *p && g_fade_nextra < 16; p++)
        if (p[0] == '0' && (p[1] | 0x20) == 'x') {
            uint32_t v = 0; int nd = 0; p += 2;
            for (;; p++) { int c = *p, d = c >= '0' && c <= '9' ? c - '0' : (c | 0x20) >= 'a' && (c | 0x20) <= 'f' ? (c | 0x20) - 'a' + 10 : -1; if (d < 0 || nd >= 8) break; v = v * 16 + d; nd++; }
            if (nd && v) g_fade_extra[g_fade_nextra++] = v;
            if (!*p) break;
        }
    static const uint8_t want_fade[8] = { 0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54 };            /* push r15; push r14; push r13; push r12 */
    static const uint8_t want_out[9]  = { 0x48, 0x83, 0xec, 0x38, 0x4c, 0x8d, 0x44, 0x24, 0x34 };      /* sub rsp,0x38; lea r8,[rsp+0x34] */
    static const uint8_t want_in[9]   = { 0x48, 0x83, 0xec, 0x28, 0x48, 0x8d, 0x54, 0x24, 0x24 };      /* sub rsp,0x28; lea rdx,[rsp+0x24] */
    static const uint8_t want_draw[10] = { 0x48, 0x83, 0xec, 0x28, 0x8a, 0x05, 0xfa, 0x80, 0x23, 0x09 }; /* sub rsp,0x28; mov al,[rip+0x92380fa] */
    static const uint8_t want_quad[9] = { 0x48, 0x83, 0xec, 0x28, 0xe8, 0x27, 0x00, 0x00, 0x00 };      /* sub rsp,0x28; call +0x5975440 */
    static const uint8_t want_reset[7] = { 0x89, 0x0d, 0x0a, 0xbf, 0xad, 0x01, 0xc3 };                 /* mov [rip+0x1adbf0a],ecx; ret */
    int n = 0, draw = 0;
    if (install_jmp_hook("fade (every fade)", g_base + RVA_FADE, want_fade, 8, (void *)hk_fade, (void *volatile *)&g_fade_tramp)) n++;
    if (g_fade_tramp) {     /* the wrappers only tag the caller for the hook above */
        if (install_jmp_hook("fade (plain black fade-out)", g_base + RVA_FADEOUT_S, want_out, 9, (void *)hk_fadeout_s, (void *volatile *)&g_fadeout_s_tramp)) n++;
        if (install_jmp_hook("fade (plain black fade-in)", g_base + RVA_FADEIN_S, want_in, 9, (void *)hk_fadein_s, (void *volatile *)&g_fadein_s_tramp)) n++;
    }
    if (g_fade_mode && g_fade_tramp && g_fadeout_s_tramp) {
        if (memcmp(g_base + RVA_FADE_QUAD, want_quad, 9) || memcmp(g_base + RVA_FADE_RESET, want_reset, 7))
            logf_("fade: the game's fade drawing code is not as expected: the draw is left alone, nothing will be hidden");
        else if (install_jmp_hook("fade (the draw)", g_base + RVA_FADE_DRAW, want_draw, 10, (void *)hk_fade_draw, (void *volatile *)&g_fade_draw_unused)) draw = 1;
    }
    char ex[16 * 12 + 1]; ex[0] = 0; for (int i = 0, o = 0; i < g_fade_nextra; i++) o += sprintf(ex + o, " +0x%x", (unsigned)g_fade_extra[i]);
    logf_("phone black-out: %s; %d of 3 fade calls watched, the game's fade draw %s; hidden: %s%s%s (file vrprobe-fade.txt: off / short / 0x.. callers; a hide ends with the game's fade or after 3 s)",
        !g_fade_mode ? "OFF (vrprobe-fade.txt says off): fades are only logged" : draw ? "ON" : "NOT ON (hooks missing): fades are only logged",
        n, draw ? "replaced by ours" : "left as it is",
        !g_fade_mode || !draw ? "nothing" : g_fade_mode == 2 ? "every plain black engine fade of 700 ms or less, and the phone's hold" : "the phone's black hold (asked from game +0xddd2fa)",
        ex[0] ? "; also callers" : "", ex);
}
/* v56: PROCESSOR LOAD. Every 10 s: how much processor time each of the process's threads used (GetThreadTimes), as a share
   of one core; the busiest eight are logged with their names (GetThreadDescription, where the runtime or the game named them). */
struct tload { DWORD tid; uint64_t t, d; int seen; char name[48]; };
static struct tload g_tl[1024]; static int g_ntl;
static uint64_t ft64(FILETIME a) { return ((uint64_t)a.dwHighDateTime << 32) | a.dwLowDateTime; }
static DWORD WINAPI load_thread(LPVOID unused) {
    (void)unused;
    typedef HRESULT (WINAPI *gtd_t)(HANDLE, PWSTR *);
    gtd_t gtd = (gtd_t)(void *)GetProcAddress(GetModuleHandleA("kernel32.dll"), "GetThreadDescription");
    DWORD pid = GetCurrentProcessId(); SYSTEM_INFO si; GetSystemInfo(&si);
    LARGE_INTEGER qf, q0, q1; QueryPerformanceFrequency(&qf); QueryPerformanceCounter(&q0);
    uint64_t p0 = 0; LONG64 c0 = g_ffx_calls; LONG lf = 0;
    for (int round = 0; ; round++) {
        if (round) Sleep(10000);
        HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0);
        if (snap == INVALID_HANDLE_VALUE) continue;
        QueryPerformanceCounter(&q1); double wall = (double)(q1.QuadPart - q0.QuadPart) / (double)qf.QuadPart; q0 = q1;
        FILETIME c, e, k, u; uint64_t p1 = p0;
        if (GetProcessTimes(GetCurrentProcess(), &c, &e, &k, &u)) p1 = ft64(k) + ft64(u);
        for (int i = 0; i < g_ntl; i++) { g_tl[i].seen = 0; g_tl[i].d = 0; }
        THREADENTRY32 te; te.dwSize = sizeof te; int alive = 0;
        if (Thread32First(snap, &te)) do {
            if (te.th32OwnerProcessID != pid) continue;
            HANDLE h = OpenThread(THREAD_QUERY_LIMITED_INFORMATION, FALSE, te.th32ThreadID);
            if (!h) continue;
            if (GetThreadTimes(h, &c, &e, &k, &u)) {
                uint64_t t = ft64(k) + ft64(u); int i; alive++;
                for (i = 0; i < g_ntl && g_tl[i].tid != te.th32ThreadID; i++) ;
                if (i == g_ntl && g_ntl < 1024) {
                    g_ntl++; g_tl[i].tid = te.th32ThreadID; g_tl[i].t = round ? 0 : t; g_tl[i].name[0] = 0;
                    PWSTR w = 0;
                    if (gtd && gtd(h, &w) >= 0 && w) { WideCharToMultiByte(CP_UTF8, 0, w, -1, g_tl[i].name, sizeof g_tl[i].name - 1, 0, 0); g_tl[i].name[sizeof g_tl[i].name - 1] = 0; LocalFree(w); }
                }
                if (i < g_ntl) { g_tl[i].d = t >= g_tl[i].t ? t - g_tl[i].t : 0; g_tl[i].t = t; g_tl[i].seen = 1; }
            }
            CloseHandle(h);
        } while (Thread32Next(snap, &te));
        CloseHandle(snap);
        { int w = 0; for (int i = 0; i < g_ntl; i++) if (g_tl[i].seen) { if (w != i) g_tl[w] = g_tl[i]; w++; } g_ntl = w; }
        LONG64 c1 = g_ffx_calls; LONG hf = g_fh_frames;
        if (round && wall > 1.0) {
            char buf[900]; int o = 0, over80 = 0, over50 = 0; uint8_t used[1024]; memset(used, 0, sizeof used);
            double unit = wall * 1e7;     /* 100 ns units in the interval = one core fully used */
            for (int i = 0; i < g_ntl; i++) { double s = (double)g_tl[i].d / unit; if (s > 0.8) over80++; if (s > 0.5) over50++; }
            for (int r = 0; r < 8; r++) {
                int b = -1; for (int i = 0; i < g_ntl; i++) if (!used[i] && (b < 0 || g_tl[i].d > g_tl[b].d)) b = i;
                if (b < 0 || !g_tl[b].d) break;
                used[b] = 1;
                o += snprintf(buf + o, sizeof buf - o, "%s%.0f%% %s%s%s(thread %lu)%s", r ? ", " : "", 100.0 * (double)g_tl[b].d / unit,
                    g_tl[b].name[0] ? "\"" : "", g_tl[b].name, g_tl[b].name[0] ? "\" " : "", (unsigned long)g_tl[b].tid,
                    g_tl[b].tid == g_ffx_tid ? " = the thread that calls the upscaler" : g_tl[b].tid == g_present_tid ? " = the thread that presents" : "");
                if (o > (int)sizeof buf - 120) break;
            }
            logf_("processor load last %.0f s: the game used %.1f of %lu cores' time (%.0f%% of the machine), %.1f pictures a second; %d threads over 80%% of one core, %d over 50%%, %d threads in all; busiest (share of ONE core): %s",
                wall, (double)(p1 - p0) / unit, (unsigned long)si.dwNumberOfProcessors, 100.0 * (double)(p1 - p0) / unit / (double)si.dwNumberOfProcessors,
                (double)(c1 - c0) / wall, over80, over50, alive, o ? buf : "(none)");
            { static LONG64 lmn = -1; static LONG lup = -1; LONG64 mn = g_hudmenu_n; LONG up = g_hudmenu;   /* v63 */
              if (mn != lmn || up != lup) { if (lmn >= 0 || mn) logf_("HUD menus: a full-screen menu is %s (the HUD layer's average alpha %.0f%%); %lld menus so far, %lld pictures shown with the whole layer as one flat piece", up ? "UP: no true-size middle now" : "not up", (double)g_hudmenu_a * 100.0, (long long)mn, (long long)g_hudmenu_pics); lmn = mn; lup = up; } }
            { static LONG64 lmid; static int mt; LONG64 mdn = g_mid_n; if (mdn != lmid && (!lmid || ++mt >= 6)) { float cp = g_mid_cap; logf_("HUD middle: drawn by the 3D pass in %lld pictures so far, each piece at one depth, never nearer than %.0f cm", (long long)mdn, cp > 0.01f ? 100.f / cp : 0.f); lmid = mdn; mt = 0; } }
            { static LONG la, lm; LONG ra = g_resets_asked, cm = g_cuts_marked; if (ra != la || cm != lm) { logf_("camera cuts so far: the game marked %ld frames as a cut, %ld of those marks hidden; it asked the upscaler to start over %ld times, %ld held back", (long)cm, (long)g_cuts_hidden, (long)ra, (long)g_resets_held); la = ra; lm = cm; } }
            if (hf != lf || g_fh_limit) { static LONG ll; if (hf != lf || ll != g_fh_limit) logf_("fade so far: %ld hides, black left out of %ld pictures in all, %ld ended by the 3 s limit", (long)g_fh_hides, (long)hf, (long)g_fh_limit); ll = g_fh_limit; }
        }
        p0 = p1; c0 = c1; lf = hf;
    }
    return 0;
}
static DWORD WINAPI worker(LPVOID unused) {
    (void)unused;
    logf_("vrprobe v69 start (test 47: EVERY SENSE BUTTON: the controllers are now read through SteamVR's action system (the action list vrprobe-actions.json and the binding vrprobe-bindings-psvr2.json are written beside the DLL at every start), which also gives Options, Create and the PS buttons: Options = Menu (pause), Create tapped = View, Create HELD + right stick = D-pad, left PS short press = recentre, right PS short press = F7 (the runner's first-person switch); stick clicks are plain L3 / R3 again, the both-sticks layer is gone; if SteamVR refuses the list, or nothing comes through for 10 s, the controllers are read the v68 way (the file vrprobe-legacyinput.txt beside the DLL does that from the start); where SteamVR's tip and aim poses sit against the marker is logged once per hand (log lines: Sense buttons, Sense L / R); v68: SENSE CONTROLLERS: the PS VR2 Sense controllers are read from SteamVR and handed to the game as one more gamepad (a virtual pad in the runner's SDL; sticks, L2/R2, L1/R1 = LB/RB, Cross Circle Square Triangle = A B X Y; both sticks held in = second layer: right stick = D-pad, Cross = Menu, Square = View, Circle held = recentre); each tracked hand is drawn as a ball with a line of dots where it points; Ctrl+F11 = controllers on / off, Shift+F11 = markers on / off (log lines: Sense, hand markers); ARM RECORDER, read-only: pass-through hooks on the game functions that use the right arm's and hand's bone names, snapshots at view changes and on Shift+F12 into vrprobe-arm.bin (log lines: arm recorder; the file vrprobe-noarm.txt beside the DLL switches it off); v67: CAR MIRRORS AS WINDOWS: run 72's samples showed a car mirror is flat glass in the game's depth (its picture painted on, 141 px apart between the eyes) and that no reflected distance exists; now glass that is smooth, strongly reflecting, colourless, flat and at least ~17 depth texels across is given the depth of a point 10 m behind it, so the frame moves between the eyes and the picture stays behind it; near things in the mirror sit far too; needs ray reconstruction on; F12 switches windows / flat (log lines: mirrors, key F12); v66: REFLECTION PROBE, read-only: Ctrl+F12 while you look at a reflection records one sample of what the game's ray tracer knows there (how far the reflected thing is, roughness, specular, depth, colour) into vrprobe-refl-NN.bin, up to 24 (log lines: reflection probe, key Ctrl+F12); v65: EDGE FILL: the strip beside near things that only one eye sees (run 36, the tester: a smear, worst around the phone held close) now carries the background on instead of one colour per row; near things' depth is one depth texel wider so their soft edge moves with them; the depth is read where the upscaler's jitter put its samples; tighter edge test; F11 switches old / new fill (log lines: edge fill, jitter sign); v64: MAP CAMERA: while the game draws no game pictures (map, pause) its camera is left alone: no head turn, no FOV lock (run 65, the tester: in the map's tilted view the icons sat beside their places; log line: camera:); v63: MENUS IN ONE PIECE: when the HUD layer is a full-screen menu (run 64, the tester: a square in the way in the game's settings menu = the true-size middle of the lined-up HUD over the shrunk rest) the whole menu is shown as one flat piece, 70 deg wide (log lines: HUD menus); v62: UI PLANE: in Vodka's taller picture modes the game hands the display its UI as a plane of its own and Vodka lays it over the scene at the present; the HUD layer is now copied there (log lines: HUD layer: .. display plane, HUD layer, UI plane last 5 s); the lined-up middle keeps its width in degrees at any picture shape; v61: ICONS FLOAT: in the lined-up HUD the middle is no longer left inside the game picture (run 61, the tester: icons looked painted onto what is behind them, like glass); it is taken out and drawn back by the 3D pass as flat pieces, each at the nearness of the things right behind it; v60: HUD LINED UP: new HUD choice, the default now (numpad - cycles): the middle of the HUD stays in the game picture at true size, so world icons and the weapon wheel sit on their objects in 3D; everything outside the middle is shown small and flat, 70 deg wide, as before; nothing is saved between starts: every start uses the defaults (log line: HUD layer); v59: CAMERA CUT MARK: at the phone and at view changes the game marks the frame as a camera cut, and its ray-traced lighting and picture history start over from nothing (black, then dark and blurred); the mark is now cleared in the published camera frame when the camera moved less than 30 m (file vrprobe-cut.txt: off / all / metres; log lines: camera cut mark, camera cuts so far); v58: the upscaler's own start-over flag is held back at cuts too (file vrprobe-reset.txt holding off passes it on; log line: camera cut:); v57: v56 again without the old start-up depth probe, which crashed run 56 (it asked a block of memory that was not a graphics object what it was); objects are now checked harder before they are asked anything; PHONE BLACK-OUT: the black the game holds on screen while its phone camera takes over is not drawn (the game's own fade logic runs as before; every fade the game asks for is logged with who asked; a hide ends with the game's fade or after 3 s; file vrprobe-fade.txt: off / short / 0x.. callers; log lines: phone black-out, fade:); PROCESSOR LOAD: every 10 s the busiest threads' share of one core (log line: processor load); v55: INTRO SKIP: the game's start-up movies (the ones that don't loop, opened before the world is drawn) are sent to their last frame so the game ends them at once; every movie the game opens is logged (log lines: intro skip, movie opened, movie closed); a file vrprobe-intro.txt holding off turns it off; v54: AIMING: the aiming camera on foot never zooms the headset view (long guns' iron sights narrowed the game's view to 23-34 deg, which zoomed everything and switched 3D off); only scopes and binoculars zoom; hip aim leans every way, down the sights in and out only (log lines: down the sights, aiming last 5 s); v53: VODKA RUNTIME: the game's depth is also found where Vodka keeps it (+0xb0), so the 3D depth works there as in LarpCity (log line: 3D depth: the game's depth handle); v52: 3D DEPTH FOLLOWS THE UPSCALER MODE: when the game's render size changes (LarpCity's upscaler mode) the depth copies are made again at the new size, and a picture is never drawn in 3D from an old depth copy (log lines: 3D depth: the game's depth changed size, depth copies made again); v51: WEAPON IN THE VEHICLE AND THE SIGHTS EYE: with a weapon out in first person in a vehicle the head aims (turns the game's camera) as on foot, the stick lock is off then (log lines: weapon out in the vehicle, weapon in the vehicle last 5 s); while aiming on foot in 3D one eye sees the game's own picture, sights lined up, the other eye carries the whole shift (numpad 9: right eye (default) / left eye / off; log line: sights eye); the v50 lens is shelved (blurry in run 49) and off; v49: while aiming on foot (hip aim or sights) leaning works in and out only, not sideways; v48: leaning in vehicles and with a weapon out; numpad 0: vehicles and weapon out (default) / vehicles only / always in first person / off; the phone leans too; v46: CAB LOCK AND LEANING (the cab is told by +70 and the game's FOV, not by the focus values): in first person inside a vehicle the stick's up/down is locked and the view held level; the head's position moves the camera (lean to a mirror, down to the sights) in vehicles and with a weapon out in first person, 50 cm leash that slides; numpad 0: leaning in vehicles and with a weapon out (default) / always in first person / off; log lines: vehicle cab view, weapon out in first person, cab lock last 5 s, leaning last 5 s; v44: HUD LAYER: the game's UI layer (found in run 43) is copied every frame, taken out of the picture before the 3D pass, and drawn flat on top, shrunk toward the middle so all of it is in view; numpad - changes its width: 70 deg (default) / 85 / 100 / full size in place / off / 55; menus, screen mode and zoom stay one flat picture; every change of the camera profile is logged (for the stick lock in the car's first person); v43: UI layer probe follows the enhanced barriers and ExecuteIndirect draws LarpCity uses (found in run 42), and copies the candidates; v42: the D3D12 functions themselves are hooked; v40: the upscaler call follows the import LarpCity fills in, read at every call; UI layer probe, read-only, first 12 min: which of the game's render targets holds the HUD and menus (log lines UI probe, snapshots in vrprobe-ui.bin); v38: 3D depth is the default again; numpad 4: 3D / mono / depth picture / AER; v37: AER, alternate eye rendering: the camera moves to the left and right eye in turn and each eye keeps its own picture (numpad -: swap the AER eyes); v36: 3D edge fringe fix (background fills the strip only one eye sees), binoculars kept zoomed in cars, GPU time of the 3D pass logged; v35: 3D depth: the game's depth copied at every DLSS call, each eye drawn from its own position (numpad 4: 3D / depth picture / mono, numpad 6: 3D strength); FOV lock follows the picture's shape; numpad * screen mode; first/third person from the camera profile, instant; first/third person measured per camera type (orbit radius), head aiming only in first person (numpad 2: first only / every camera / off); aim vs picture centre measured, pitch input scaled by the measured response, stick up/down cancelled in first person; first/third person from the camera type running the look input; head aiming in first person only (numpad 2: first only / first only swapped / every camera / off), edge fill %ld deg; build 1.0.2.1 only)", g_overscan);
    logf_("picture size: %s", g_sz_msg[0] ? g_sz_msg : "(not looked at)");   /* v49 */
    for (int i = 0; i < 1800 && !g_base; i++) { g_base = find_game(i % 50 == 0); if (!g_base) Sleep(100); }
    if (!g_base) { logf_("live game image not found after 180 s; doing nothing"); return 0; }
    logf_("game image at %p", g_base);
    intro_hooks();   /* v55: at once, before the game opens its first movie */
    reset_opts();    /* v58 */
    cut_opts();      /* v59 */
    logf_("saved settings: OFF (the tester, 2026-12-11: every start uses the defaults, so trying a key can never stick)");   /* v60: the code is kept, not called */
    { HANDLE lt = CreateThread(0, 0, load_thread, 0, 0, 0); if (lt) CloseHandle(lt); }   /* v56 */
    void *f;
    Sleep(5000); /* let the runner finish its own import work */
    uint8_t *th = g_base + 0x5f3ffb0u;   /* the game's ffxDispatch thunk: every call goes through it */
    dump_bytes("thunk  ", th);
    f = 0;
    if (th[0] == 0xff && th[1] == 0x25) {            /* jmp [rip+x]: the import slot (or another slot) */
        void **s2 = (void **)(th + 6 + *(int32_t *)(th + 2));
        f = *s2; g_slot = (void *volatile *)s2; g_slot_last = f;
        logf_("thunk jumps through %p -> %p", s2, f);
    } else if (th[0] == 0xe9) {                     /* jmp rel32: the runner's own stub */
        f = th + 5 + *(int32_t *)(th + 1);
        logf_("thunk jumps straight to the runner's stub %p", f);
    } else if (th[0] == 0x48 && th[1] == 0xb8 && th[10] == 0xff && th[11] == 0xe0) { /* mov rax, imm64; jmp rax */
        logf_("thunk jumps (mov rax/jmp rax) to %p: this form is not hooked yet; doing nothing", *(void **)(th + 2));
        return 0;
    }
    if (!is_exec(f)) { logf_("thunk form not known or target %p not code; doing nothing", f); return 0; }
    g_orig = (ffxDispatch_t)f;
    int used = th[0] == 0xe9 ? 5 : 6;
    for (int i = used; i < 16; i++)
        if (th[i] != 0xcc && th[i] != 0x90 && th[i] != 0x00) { logf_("thunk has no room after it (byte %d = %02x); doing nothing", i, th[i]); return 0; }
    DWORD old;
    if (!VirtualProtect(th, 16, PAGE_EXECUTE_READWRITE, &old)) { logf_("VirtualProtect failed %lu", GetLastError()); return 0; }
    /* jmp [rip+2] ; int3 int3 ; dq hook  -- address first, then the 8-byte head in one aligned write */
    *(void *volatile *)(th + 8) = (void *)hook_entry;
    uint64_t head = 0xcccc0000000225ffull; 
    InterlockedExchange64((volatile LONG64 *)th, (LONG64)head);
    VirtualProtect(th, 16, old, &old);
    FlushInstructionCache(GetCurrentProcess(), th, 16);
    logf_("hooked the ffxDispatch thunk (calls went to %p). Logging once a second and on every FOV change.", f);
    dump_bytes("thunk now", th);
    dump_bytes("call   ", g_base + 0x28f03dbu);
    { uint8_t *c = g_base + 0x28f03dbu;
      if (c[0] == 0xe8) { uint8_t *t2 = c + 5 + *(int32_t *)(c + 1);
          logf_("the game's call goes to %p (%s)", t2, t2 == th ? "our thunk: good" : "NOT the thunk: the runner rewrote the call"); } }
    LONG64 lastcalls = -1;
    for (int t = 0; t < 1800; t++) {          /* watch for an hour */
        Sleep(2000);
        if (*(void **)(th + 8) != (void *)hook_entry || th[0] != 0xff) { dump_bytes("thunk rewritten by someone else", th); break; }
        if (t == 15 && g_calls == 0) logf_("still no ffxDispatch calls 30 s after hooking (fine in menus or loading)");
        if (g_calls > 0 && lastcalls == 0) logf_("calls started");
        static int watched; static int since;
        if (g_calls > 0 && !watched && ++since >= 3) { watched = 1;
            fade_hooks();   /* v56 */
            if (install_cam_hook()) { HANDLE kt = CreateThread(0, 0, key_thread, 0, 0, 0); if (kt) CloseHandle(kt);
                HANDLE ht = CreateThread(0, 0, head_thread, 0, 0, 0); if (ht) CloseHandle(ht);
                install_present_hook(); arm_install(); } }
        lastcalls = g_calls;
    }
    return 0;
}

/* v49: a picture size LarpCity does not offer (the headset's own shape). larp.exe v1.3.0 matches LARP_RESOLUTION / settings.ini
   against a fixed list; each entry = (name pointer, length, width * 65536 + height as a double), two copies of the table
   (rva 0xddbc90.. and 0xe184a0.., 0x18 apart). The entry "1664x936" (never used here) gets the size in mods\vrprobe-size.txt
   ("WIDTHxHEIGHT", 16-pixel steps), in memory only, at load (before LarpCity reads its settings, if mods load first: the
   log of the run tells). launch.ps1 then asks for LARP_RESOLUTION=1664x936. No file = nothing patched. */
static int g_sz_w, g_sz_h, g_sz_state; static char g_sz_msg[200];   /* state: 0 no file, 1 patched, -1 failed */
static void larp_size_patch(void) {
    char path[MAX_PATH]; strcpy(path, g_logpath); char *sl = strrchr(path, '\\'); strcpy(sl ? sl + 1 : path, "vrprobe-size.txt");
    HANDLE f = CreateFileA(path, GENERIC_READ, FILE_SHARE_READ, 0, OPEN_EXISTING, 0, 0);
    if (f == INVALID_HANDLE_VALUE) { strcpy(g_sz_msg, "no vrprobe-size.txt: LarpCity's own sizes"); return; }
    char buf[64]; DWORD n = 0; ReadFile(f, buf, sizeof buf - 1, &n, 0); CloseHandle(f); buf[n] = 0;
    int w = 0, h = 0; const char *q = buf; while (*q == ' ' || *q == '\t' || *q == '\r' || *q == '\n') q++;
    while (*q >= '0' && *q <= '9' && w < 100000) w = w * 10 + (*q++ - '0');
    if (*q == 'x' || *q == 'X') { q++; while (*q >= '0' && *q <= '9' && h < 100000) h = h * 10 + (*q++ - '0'); }
    g_sz_w = w; g_sz_h = h; g_sz_state = -1;
    if (w < 1280 || w > 8192 || h < 720 || h > 8192 || (w & 15) || (h & 15)) { sprintf(g_sz_msg, "vrprobe-size.txt holds %dx%d: not a size I take (1280-8192 x 720-8192, steps of 16)", w, h); return; }
    uint8_t *base = (uint8_t *)GetModuleHandleA(0);
    IMAGE_DOS_HEADER *dh = (IMAGE_DOS_HEADER *)base; IMAGE_NT_HEADERS64 *nh = base ? (IMAGE_NT_HEADERS64 *)(base + dh->e_lfanew) : 0;
    if (!nh || nh->FileHeader.TimeDateStamp != 0x6b18a727u || nh->OptionalHeader.SizeOfImage != 0x3140000u) {
        sprintf(g_sz_msg, "not the larp.exe I know (v1.3.0): stamp %08lx image %lx: nothing patched", nh ? (unsigned long)nh->FileHeader.TimeDateStamp : 0ul, nh ? (unsigned long)nh->OptionalHeader.SizeOfImage : 0ul); return; }
    static const uint32_t ent[2] = { 0xddbd08u, 0xe18518u }; int done = 0;
    for (int i = 0; i < 2; i++) {
        uint8_t *e = base + ent[i]; const char *nm = *(const char **)e; uint64_t ln = *(uint64_t *)(e + 8); double v = *(double *)(e + 16);
        if ((uint8_t *)nm < base || (uint8_t *)nm > base + 0x3140000u - 16 || ln != 8 || memcmp(nm, "1664x936", 8) || v != 109052840.0) continue;
        DWORD old; if (!VirtualProtect(e + 16, 8, PAGE_READWRITE, &old)) continue;
        *(double *)(e + 16) = (double)w * 65536.0 + (double)h; VirtualProtect(e + 16, 8, old, &old); done++; }
    g_sz_state = done == 2 ? 1 : -1;
    sprintf(g_sz_msg, "LarpCity's list entry 1664x936 now means %dx%d in %d of 2 tables%s", w, h, done, done == 2 ? "" : " (NOT as expected)");
}
BOOL WINAPI DllMain(HINSTANCE inst, DWORD reason, LPVOID r) {
    (void)r;
    if (reason == DLL_PROCESS_ATTACH) {
        DisableThreadLibraryCalls(inst);
        InitializeCriticalSection(&g_cs);
        GetModuleFileNameA(inst, g_logpath, MAX_PATH);
        strcpy(g_dumppath, g_logpath);
        char *s = strrchr(g_logpath, '\\'); if (s) strcpy(s + 1, "vrprobe.log"); else strcpy(g_logpath, "vrprobe.log");
        s = strrchr(g_dumppath, '\\'); if (s) strcpy(s + 1, "vrprobe-view.bin"); else strcpy(g_dumppath, "vrprobe-view.bin");
        larp_size_patch();   /* v49: before anything else runs */
        HANDLE t = CreateThread(0, 0, worker, 0, 0, 0);
        if (t) CloseHandle(t);
    }
    return TRUE;
}
