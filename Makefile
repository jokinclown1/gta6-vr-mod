# Builds build/vrprobe.dll with MinGW-w64 GCC (Linux, WSL or MSYS2).
ifeq ($(origin CC),default)
CC      = x86_64-w64-mingw32-gcc
endif
CFLAGS  ?= -O2
# COBJMACROS + WIDL_C_INLINE_WRAPPERS: the source calls D3D12 / DXGI through the C helpers,
# including the ones that return a struct (GetDesc and friends).
CFLAGS  += -DCOBJMACROS -DWIDL_C_INLINE_WRAPPERS
LDFLAGS += -shared -static-libgcc

build/vrprobe.dll: src/vrprobe.c
	mkdir -p build
	$(CC) $(CFLAGS) -o $@ $< $(LDFLAGS)

package: build/vrprobe.dll
	cp dist/vrprobe-noarm.txt build/

clean:
	rm -rf build

.PHONY: package clean
