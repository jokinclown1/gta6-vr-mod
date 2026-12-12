# GTA VI VR mod (test build v69)

An unofficial, fan-made mod that shows the PC-translated Xbox build of GTA VI in a
SteamVR headset: head tracking, stereo 3D made from the game's depth buffer, the
HUD as a flat layer, and head aiming in first person.

> **Motion controls are NOT implemented yet.** Your hands are not tracked into the
> game: no arms, no aiming or grabbing with the controllers. PS VR2 Sense controllers
> only work as an ordinary gamepad (sticks and buttons), the same as holding an Xbox pad.
>
> **A traditional gamepad (Xbox or similar) is the recommended way to play.** Using the
> Sense controllers as a pad is optional and less tested.

## ⬇️ Download

**[Download test build v69 (zip)](https://github.com/jokinclown1/gta6-vr-mod/releases/download/v69/gta6-vr-mod-test-v69.zip)**
(or see [Releases](https://github.com/jokinclown1/gta6-vr-mod/releases)). Nothing to build: unzip, then follow
[Installing](#installing) below. The source code and build steps further down are only for people who want to change the mod.

> **Status: experimental test build.** It has been tested on one PC only
> (PS VR2 through SteamVR, NVIDIA RTX card, Vodka runtime). Expect rough edges.

> This project is not affiliated with, endorsed by or connected to Rockstar Games,
> Take-Two Interactive, Valve, Sony or NVIDIA. All trademarks belong to their owners.
> This repository contains **no game files, no runtime files and no game assets**.
> You need your own legally obtained copy of the game.

## What you need

- The game build **1.0.2.1** (`game_scarlett_master.exe`, SHA-256
  `e95020b2fa4a721db3df59fdecf75621730ac559d8835252f6c3b658d5a08993`).
  The mod uses fixed addresses in this build and will not work on any other.
- The **Vodka** runtime, already running the game well without VR.
- An **NVIDIA** card with **DLSS** switched on in Vodka (any mode except "native").
  The 3D depth is picked up at the DLSS step: without DLSS you get head tracking but
  no 3D. Ray reconstruction is needed for the car-mirror depth.
- **SteamVR**, started with the headset on before the game.
- Valve's **OpenVR** library `openvr_api.dll` 2.15.6 (already in the download zip, as `vrprobe-openvr.bin`).
- **A traditional gamepad (recommended)**, e.g. an Xbox controller.
- A numpad for the mod's keys.

## Installing

1. Close the game.
2. Make a folder called `mods` beside `vodka.exe` (if there is none).
3. Copy the three files from the downloaded zip into it: `vrprobe.dll`,
   `vrprobe-openvr.bin` and `vrprobe-noarm.txt`. That's all.

   (Building it yourself instead? You need:
   - `vrprobe.dll` built as described under Building
   - `vrprobe-openvr.bin`: Valve's `openvr_api.dll` 2.15.6, **renamed**. Get it
     from the official release
     <https://github.com/ValveSoftware/openvr/releases/tag/v2.15.6>
     (file `bin/win64/openvr_api.dll` in the source archive).
   - `vrprobe-noarm.txt` from [`dist/`](dist/) (switches off research hooks you don't need).)
4. Start SteamVR, then the game. Vodka's log should say `Mod vrprobe loaded`.
   The mod writes its own log to `mods\vrprobe.log`.

No game files and no runtime files are changed on disk. Nothing is saved between
starts. To remove the mod, delete `vrprobe.dll` from the `mods` folder.

Keys, controller layout, known problems and what to report are in
[docs/tester-readme-v69.txt](docs/tester-readme-v69.txt).

## Building

The mod is one C file, [`src/vrprobe.c`](src/vrprobe.c), built with MinGW-w64 GCC.
It has no third-party source code or headers beyond the MinGW-w64 Windows headers;
OpenVR, SDL3 and the D3D compiler are loaded at run time.

Linux / WSL:

```sh
sudo apt-get install gcc-mingw-w64-x86-64
make package          # -> build/vrprobe.dll, build/vrprobe-noarm.txt
```

Windows (MSYS2 UCRT64 or MINGW64 shell):

```sh
pacman -S --needed make mingw-w64-x86_64-gcc
make CC=gcc package
```

The exact command is:

```sh
x86_64-w64-mingw32-gcc -O2 -DCOBJMACROS -DWIDL_C_INLINE_WRAPPERS \
    -o build/vrprobe.dll src/vrprobe.c -shared -static-libgcc
```

The GitHub Actions workflow in `.github/workflows/build.yml` builds the same DLL
on every push.

## How it works (short)

- Hooks the game's FidelityFX upscaler import (`ffxDispatch`) to learn the camera,
  field of view and render size each frame, and copies the depth buffer at the
  runtime's DLSS call.
- Turns the game's camera with the headset's rotation, and renders each eye by
  re-projecting the game's picture with its depth (one rendered view per frame,
  so the frame rate stays the game's own).
- Submits the eye pictures to SteamVR through OpenVR's compositor.
- Finds the game's UI layer and draws it flat in front of the player.
- Reads the Sense controllers' sticks and buttons from SteamVR and hands them to
  the runtime's SDL3 as a virtual gamepad (no motion controls).

## Known limits

See the tester notes. In short: the frame rate is the game's own (about 30-45 fps
on the test PC), short black frames at camera cuts and when the phone comes up,
**no motion controls yet** (the Sense controllers are only a gamepad), untested on other headsets and controllers.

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
