# Shell loop test

`loop.c` runs two nodes in one process, connected over 127.0.0.1 through the shell of the target. It uses standard C only, so the same file runs on Linux, macOS and Windows. It is test code; the library itself is pure assembly.

| Round | Keys |
|---|---|
| 1 | A Ed25519, B secp256k1 |
| 2 | A secp256k1, B Ed25519 |

Each round:

- A and B each bind a UDP socket on 127.0.0.1, port 0.
- B dials A with the peer ID of A; each checks the host key of the other in CONNECTED.
- B opens a stream, writes 256 KiB, and closes its side; A echoes the bytes, then closes its side; B checks every byte and the end of the stream.
- B closes the connection: B hears LOCAL, A hears PEER.

It prints "FUNCTION <name> PASS" for each shell function when both rounds pass, and FAIL with the step that failed otherwise. `TRACE=1` prints every action.

The [Linux](../../platform/linux/build.sh), [Windows](../../platform/windows/build.sh)
and [macOS](../../platform/macos/build.sh) builds produce the loop.
[Docker](../runner/docker.sh), [the Mac runner](../runner/macos.sh) and CI run it.

On macOS, the [loop build](../../platform/macos/loop.sh) uses Clang and
ld64.lld from the [pinned LLVM 23.1.5 image](../../platform/linux/Dockerfile)
for both architectures, targeting macOS 11.0. This keeps the call windows
and import stubs reproducible across host Xcode versions. The cross-build
uses [C declarations](../../platform/macos/loop-libc.h) and an
[import list](../../platform/macos/loop-system.tbd) for the system library.
The signed executable loads /usr/lib/libSystem.B.dylib on the test Mac.
The Mac runner requests binding at launch. As required by the shell
proofs, the trusted loader must resolve each modeled slot before use,
keep it stable and exclude symbol interposition. The linked checker
checks the static binding and slot mapping. The native rounds exercise
the real system calls.
