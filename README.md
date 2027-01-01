# GTA VI VR mod (test build v265)

An unofficial, fan-made mod that puts the PC-translated Xbox build of GTA VI in a
SteamVR headset: head tracking, 3D from the game's depth, and **full motion controls**
(your arms in the game, the gun in your hand, aim by pointing, two-hand grips, reloads,
melee by swinging, room-scale walking and crouching).

## Download

**[Download v265 (zip)](https://github.com/jokinclown1/gta6-vr-mod/releases/download/v265/gta6-vr-mod-v265.zip)**
(or see [Releases](https://github.com/jokinclown1/gta6-vr-mod/releases)).

> **Experimental.** Tested on one PC only (PS VR2 + Sense controllers through SteamVR,
> NVIDIA card, Vodka runtime). Expect rough edges.
>
> Not affiliated with Rockstar Games, Take-Two, Valve, Sony or NVIDIA. This repository
> has **no game files, no runtime files and no game assets**. You need your own copy of the game.

## What you need

- Game build **1.0.2.1** (`game_scarlett_master.exe`). Other builds will not work.
- The **Vodka** runtime, already running the game well without VR.
- An **NVIDIA** card with **DLSS** on in Vodka (any mode except "native"). Without DLSS there is no 3D.
- **SteamVR**, started with the headset on before the game.
- **PS VR2 Sense controllers** (the only ones tested). A normal gamepad also works (head aiming, no arms).

## Install

1. Close the game.
2. Make a folder called `mods` beside `vodka.exe` (if there is none).
3. Unzip **everything** from the download into that `mods` folder.
4. Start SteamVR, then the game, then switch to first person.

To remove it, delete `vrprobe.dll` from `mods`. Nothing in the game or the runtime is changed on disk.

## Controls (Sense controllers)

| Do this | What happens |
|---|---|
| Raise your gun hand | Aim (the gun shoots where your hand points) |
| **R2** | Fire |
| **L2** with your other hand on the gun | Hold the gun with both hands (any gun with a grip, snipers too) |
| Hold **R3** with a sniper | Scope view |
| **Square** | Reload (only when you press it) |
| Swing a hand fast | Melee: the gun hand swings the weapon, the empty hand punches |
| Push both hands forward | Grab |
| **Cross** | Jump / vault. Hold Cross in the air = ragdoll |
| **Circle** or squat for real | Crouch |
| Walk around your room | Your body walks with you |
| Tap **R3** | Waist bend on / off (1 buzz on, 2 buzzes off) |
| Hold **Create** + right stick | D-pad. **D-pad left = swap the gun to the other hand** |
| Tap **Create** | View |
| **Options** | Pause |
| Left **PS** button | Recentre |
| Right **PS** button | First person / third person |

Pick up a normal gamepad at any time to play with head aiming instead (the mod switches by itself).

## What you can do

**[See the features in action, with clips from the game](FEATURES.md)**

- Shoot in mid-air: jumps, vaults, slides over cars, drops and long falls.
- Hold Cross in the air to ragdoll. Long falls ragdoll just before the ground.
- Parachute landings ragdoll at the touchdown instead of glitching.
- Swing at doors to kick them open, and use R1 for cover.
- Carry a keg or tank: R2 throws it, Square drops it.
- Shoot from either hand. Reloads work in both hands.
- Shots leave along the barrel you are holding. Each pull of a pistol is one round.
- The gun buzzes on every shot (harder for shotguns and snipers).
- Your clothes, sleeves and watch follow your arms in first person.
- Crouch by squatting for real, and lean with the waist bend (tap R3).
- The game never reloads on its own. Only your Square does.
- The view stays steady during parkour.

## Good to know

- Motion controls work in **first person** on foot. Third person and vehicles are the game's own controls.
- In mirrors and shadows, the body shows the game's own weapon animations, not your arms.
- The small `vrprobe-*.txt` files in the zip switch off unfinished parts. Keep them.
- The mod writes logs and study files into `mods` (they can get large). Delete them whenever you like.
  If something goes wrong, `mods\vrprobe.log` is what helps.

## Physical reloading

Reloading by hand (dropping the magazine, putting in a new one, pulling the slide) is **not
planned** for this mod. It is beyond the scope of this project. Square plays the game's own
reload animation instead.

That said, if there's a gun nut out there who wants to take on physical reloading and weapon
handling, go for it. It will probably take a while, which is why I'm not doing it myself. But if
you do build it, let me know, because I really want to try it out. Opening an
[issue](https://github.com/jokinclown1/gta6-vr-mod/issues) here is the easiest way to reach me.

## Using or changing this mod

You are welcome to take parts of this mod, change it, or build your own mod from it. All that is
asked is credit: name this project, and the sources listed under [Credits](#credits) that your
part builds on. Keep the licence text with the code, as the [MIT Licence](LICENSE) says.

## Building

One C file, [`src/vrprobe.c`](src/vrprobe.c), built with MinGW-w64 GCC:

```sh
make package          # -> build/vrprobe.dll
```

(`x86_64-w64-mingw32-gcc -O2 -DCOBJMACROS -DWIDL_C_INLINE_WRAPPERS -o build/vrprobe.dll src/vrprobe.c -shared -static-libgcc`)

Valve's `openvr_api.dll` 2.15.6, renamed to `vrprobe-openvr.bin`, goes beside it
(<https://github.com/ValveSoftware/openvr/releases/tag/v2.15.6>, file `bin/win64/openvr_api.dll`).

## Credits

- **thenayr** – [VIVR](https://github.com/thenayr/vivr), the PS5 VR mod for the
  same game build. Its depth-based stereo approach and its notes on where the game
  keeps its camera inspired this PC mod. No VIVR code is included here.
- **dariulone** – [VI-vr-port](https://github.com/dariulone/VI-vr-port), reverse-
  engineering notes for a native VR port of the same executable, used as a reference
  for bone names. No code from it is included.
- **skuza** – the **Vodka** runtime (a fork of larp) that this mod loads into, and
  the larp / LarpCity family of runtimes it builds on. The mod talks to their
  in-memory objects but includes none of their code.
- **Valve** – [OpenVR](https://github.com/ValveSoftware/openvr) (BSD 3-Clause),
  loaded at run time.
- **SDL** – [SDL3](https://github.com/libsdl-org/SDL) (zlib licence): the
  runtime's copy is used at run time for the virtual gamepad.
- **MinGW-w64** and **GCC** – the compiler, Windows headers and runtime the DLL is built with.
- Everyone who tested builds and sent logs.

See [THIRD-PARTY-NOTICES.md](THIRD-PARTY-NOTICES.md) for licences.

## Licence

The mod's source is released under the [MIT Licence](LICENSE). Third-party
components keep their own licences.
