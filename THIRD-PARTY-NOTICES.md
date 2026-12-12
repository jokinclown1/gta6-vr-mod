# Third-party notices

This repository's own code is under the MIT Licence (see `LICENSE`). It contains
no third-party source code. The components below are used at build time or at
run time, or are shipped beside the mod in release packages.

## OpenVR (Valve Corporation) – BSD 3-Clause

The mod loads Valve's `openvr_api.dll` at run time, from a file named
`vrprobe-openvr.bin` beside the mod. The DLL is **not** in this repository.
Release packages that include it ship it unchanged (apart from its name) with
this licence. Source: <https://github.com/ValveSoftware/openvr> (tag v2.15.6).
The mod also uses OpenVR's published interface names and function-table layouts.

```
Copyright (c) 2015, Valve Corporation
All rights reserved.

Redistribution and use in source and binary forms, with or without modification,
are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
this list of conditions and the following disclaimer in the documentation and/or
other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its contributors
may be used to endorse or promote products derived from this software without
specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

## SDL3 – zlib licence

At run time the mod calls functions of the `SDL3.dll` that the game runtime has
already loaded (to add a virtual gamepad). SDL is not included or redistributed.
<https://github.com/libsdl-org/SDL>, Copyright (C) 1997-2025 Sam Lantinga.

## D3DCompiler / Direct3D 12 / Windows – Microsoft

`d3dcompiler_47.dll`, `d3d12.dll` and other system DLLs are loaded from Windows at
run time. Nothing from Microsoft is redistributed.

## MinGW-w64 and GCC

The DLL is built with GCC and the MinGW-w64 headers and runtime.
`libgcc` is linked statically under the GCC Runtime Library Exception, which puts
no licence terms on the resulting DLL. The MinGW-w64 runtime start-up code is
under permissive licences (see the MinGW-w64 project's `COPYING` files).

## Projects credited for ideas or reference (no code included)

- VIVR by thenayr – GPL-3.0 – <https://github.com/thenayr/vivr>
- VI-vr-port by dariulone – MIT – <https://github.com/dariulone/VI-vr-port>
- Vodka by skuza (larp fork) – the runtime the mod loads into

## The game

Grand Theft Auto VI is © Rockstar Games / Take-Two Interactive. No part of the
game is included. Addresses and structure offsets in the source are facts about
one build, found by the authors' own study of a legally obtained copy.
