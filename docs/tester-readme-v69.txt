GTA VI in VR - test build v69 (for the Vodka runtime)
======================================================

What this is
------------
A mod DLL that shows the game in a SteamVR headset: head tracking, 3D from the
game's depth, the HUD as a flat layer, head aiming in first person, and the
PS VR2 Sense controllers as the game's gamepad.

It has been tested on ONE PC only (PS VR2 through SteamVR, NVIDIA RTX card,
Vodka runtime). Expect rough edges. Use it at your own risk and keep a way back
(see "Removing it").

What you need
-------------
- The game build 1.0.2.1 (game_scarlett_master.exe, SHA-256
  e95020b2fa4a721db3df59fdecf75621730ac559d8835252f6c3b658d5a08993).
  The mod checks nothing else and will not work on another build.
- The Vodka runtime, already running the game well without VR.
- An NVIDIA card with DLSS upscaling switched on in Vodka (any mode except
  "native"). The 3D depth is picked up at the DLSS step, so without DLSS there
  is head tracking but no 3D. Ray reconstruction on is needed for car mirrors.
- SteamVR, started with the headset on BEFORE the game.
- A numpad for the mod's keys.

Installing
----------
1. Close the game.
2. Make a folder called "mods" beside vodka.exe (if there is none).
3. Copy these three files into it:
     vrprobe.dll
     vrprobe-openvr.bin     (Valve's openvr_api.dll 2.15.6, renamed)
     vrprobe-noarm.txt      (switches off research hooks you don't need)
4. Start SteamVR, then the game. Vodka's log should say "Mod vrprobe loaded".
   The mod writes its own log to mods\vrprobe.log.

No game files and no Vodka files are changed. Nothing is saved between starts:
every start uses the defaults.

Keys (numpad, the game's window must be the active window)
----------------------------------------------------------
  +   VR on / off                      5   recentre
  4   3D / mono / depth picture / AER  6   3D strength
  2   head aiming: first person / every camera / off
  -   HUD layer: width and style       *   screen mode (flat screen)
  8   sharpening                       0   leaning (head moves the camera)
  9   sights eye while aiming          7   field of view lock
  .   zoom for scopes and binoculars   /   depth of field
  F11 edge fill old / new              F12 car mirrors as windows / flat
  Ctrl+F11  hand controllers on / off  Shift+F11  hand markers on / off

PS VR2 Sense controllers
------------------------
They show up to the game as a second gamepad, so a normal pad keeps working.
  Sticks, L2 / R2, L1 / R1 (= LB / RB), Cross Circle Square Triangle (= A B X Y),
  stick clicks (= L3 / R3)
  Options          pause menu
  Create, tapped   view button
  Create, held     the right stick is the D-pad
  Left PS, short   recentre
  Right PS, short  F7 (Vodka's first-person switch)
Each tracked hand is drawn as a ball with a line of dots.
Other VR controllers have NOT been tested. SteamVR may offer to remap them.
If the controllers do nothing, put an empty file called
vrprobe-legacyinput.txt in the mods folder: that uses SteamVR's plain
controller state (no Options, Create or PS buttons).

How it is meant to be played
----------------------------
First person (F7 in Vodka). There the head steers the aim. In third person the
game keeps its own camera and aiming and the headset only looks around.

Known problems
--------------
- The frame rate is the game's own (about 30 to 45 on the test PC).
- The picture goes black for a moment at camera cuts and when the phone
  comes up.
- A parked vehicle can turn black or vanish at some distance (cause not found).
- "Native" upscaling breaks the lighting. Use a DLSS mode.
- With the default 16:9 picture the view is less tall than the headset's.
  The taller picture used on the test PC needs extra set-up that is not in
  this package.
- No motion-controlled arms or gun yet: the controllers are a gamepad.
- Wet roads, water and shop windows have no depth in their reflections.

Removing it
-----------
Delete vrprobe.dll from the mods folder (the other files do nothing alone).

Useful things to report
-----------------------
Your headset and controllers, graphics card, Vodka version, what you saw, and
the file mods\vrprobe.log from that run.

Licence note
------------
vrprobe-openvr.bin is Valve's OpenVR library, unchanged apart from its file
name. Its licence is in OPENVR-LICENSE.txt.
