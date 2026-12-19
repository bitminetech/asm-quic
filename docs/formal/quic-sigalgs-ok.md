# `quic_sigalgs_ok` development verification

**Current caller coverage.** Only ClientHello calls this leaf. The [current binding](../../lean/Expected/QuicSigalgsOkBaseline.lean) gives the call address, encoding and continuation for each runner. The CertificateRequest parser reads its own bounded fields and distinguishes malformed signature lists from valid lists with no match. The development records below describe the earlier linked builds.

Proof ID `equal` covers the [L0 core function](../reference/tls.md#function-quic_sigalgs_ok) from its linked entry through return to its caller. Each theorem instantiates the [section 8 baseline](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs) with the corresponding fetched ISA model, trace, and ABI.

| Profile | Theorem under `Quic.SigalgsOk` | Expected statement | Linked entry | CertificateRequest call | ClientHello call |
|---|---|---|---:|---:|---:|
| Linux ARM64 | `ARM64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicSigalgsOkARM64Baseline.lean) | `0x24f460` | `0x24f680` | `0x25059c` |
| macOS ARM64 | `ARM64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicSigalgsOkARM64Baseline.lean) | `0x100010110` | `0x100010330` | `0x10001124c` |
| Windows ARM64 | `ARM64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicSigalgsOkARM64Baseline.lean) | `0x1400193c0` | `0x1400195e0` | `0x14001a4fc` |
| Linux x86-64 | `X86_64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicSigalgsOkX86_64Baseline.lean) | `0x23f060` | `0x23f2b5` | `0x2403d0` |
| macOS x86-64 | `X86_64.macos_equal` | [`MacosExpected`](../../lean/Expected/QuicSigalgsOkX86_64Baseline.lean) | `0x100010760` | `0x1000109b5` | `0x100011ad0` |
| Windows x86-64 | `X86_64.windows_equal` | [`WindowsExpected`](../../lean/Expected/QuicSigalgsOkX86_64Baseline.lean) | `0x14001ac30` | `0x14001ae85` | `0x14001bfa0` |
| Linux RV64GC | `RISCV64.linux_equal` | [`LinuxExpected`](../../lean/Expected/QuicSigalgsOkRISCV64Baseline.lean) | `0x54500` | `0x54668` | `0x55176` |

The [frozen reference](../../lean/Reference/QuicSigalgsOk.lean) applies ETHLIB's TLS extension decoder to type 13 at revision `c8ebfeda63e6603abb6e4db4531f2888bc6b49ec`. The [agreement theorem](../../lean/Proofs/QuicSigalgsOkReference.lean) covers every byte list, including malformed lengths, empty lists, and an odd trailing byte after a matching pair. Each proof establishes the exact eight-byte decision store, status 0, memory outside the output, preserved machine state, trace footprint, and return within `28 + 9 * (extent / 2)` retired instructions. The checked scalar paths validate the full length before walking complete pairs. The leaf allocates no scratch storage. The x86-64 return consumes its eight-byte return slot.

## Entry and runtime premises

| Premise | Owner |
|---|---|
| The caller supplies the independently accessible byte extent through a readable aligned u64 and loans an aligned writable u64 for `found`. The buffers are nonwrapping. The output is disjoint from the wire span, extent word, code, and return storage. The byte span permits arbitrary byte alignment and a null address at zero extent. | Each caller bounds the TLS extension within the enclosing message and stages the extent and result in separate stack words. The platform establishes permissions and, on RV64, physical disjointness and ordinary live RAM grants. |
| The routine body and caller continuation retain their linked binding through return. The load slide preserves relative targets. | Loader and process owners supply the executable mappings, coherent instruction views, and compatible ABI and return protection state. |
| x86-64 uses RDI/RSI/RDX and the stack return slot. ARM64 uses X0/X1/X2 and X30. RV64 uses A0/A1/A2 and RA. | Each core caller provides the corresponding stack alignment, return state, and required address or control state from the Expected entry predicate. |
| The wire bytes, count, address geometry and return target are public. Unrelated memory and register contents can vary under the entry premises. | Callers govern the invocation and subsequent use of the result. The architectural trace covers instruction and data-access addresses and widths. Platform owners govern physical latency, speculation, cache behavior, and scheduling. |

RV64 uses pinned Sail fetch, decode, compressed expansion and retirement through live guest mappings. Loads use the original guest's stable RAM grants, and the only store updates the output's ordinary physical RAM and preserves the protected footprint. ARM64 uses the pinned instruction decoder and executor. The x86-64 model fetches exact checked bytes and invokes the pinned semantics for each encoding, including the return-slot read.

## Linked development builds

The seven runners were built at `adf8c5f639a78fd91fdea9a3fcc8a4b02ae9714e`. The manifest `trusted/artifacts-adf8c5f/runners.json` has SHA-256 `61f3d889ef3d0d75614c81376168b2ee005d96dbc6103f75a560d9472464708a`. The static audit `integration/quic-sigalgs-ok-linked-adf8c5f.json` has SHA-256 `dd82e19d59474810fa8a713f867afc7227f4c4d13b12778f53c5499aa6c6a1ea`.

Each profile has two direct calls, from `quic_on_cr` and `quic_on_client_hello`, and zero nested callees. The audit checked backing and fixup exclusions for the executable ranges, the caller argument staging, the encoded targets in the table, and the continuations. The replay compared all 116 ARM64 bytes, 90 x86-64 bytes, and 80 RV64 instruction bytes plus the next two checked fetch bytes with the sealed runner images.

The focused harness passed 134,929 cases per executable body on all seven profiles and four runnable environments. It covered every u16 length prefix on a four-byte input, every match position and byte alignment at extents through 128, long boundary lengths through 65,536, null/empty input, and output canaries and memory preservation. The four runnable environments passed the integrated QUIC suites. The fixture `quic-sigalgs-ok-agent/focused-adf8c5f/vectors.c` has SHA-256 `1dc47efa177536bc851994316b1b8604856dd045536d0e6c9a63c3caebae0edb`. The results in `integration/focused-images-adf8c5f/quic_sigalgs_ok.log` have SHA-256 `eb0551a402d925555fb158d1d3e3c739f1a4e03dfa8f45445a176646542fc7aa`. Direct evaluation of the ETHLIB adapter also passed nine representative vectors.

## Independent replay

The replay built the candidate-free source archives and the separately sealed ETHLIB closure into fresh object directories with Lean 4.29.1, `--trust=0` and warnings treated as errors. It then compiled the candidate sources against those objects and the reviewed ISA OLean closures under `put24-arm64-f237434`, `put24-x86-3a1ce9d`, and `put24-riscv64-4d891dd`. [CheckScoped](../../tests/runner/lean/CheckScoped.lean) checked declaration providers, independent statement equality and transitive axioms. The roots used only `propext`, `Classical.choice`, and `Quot.sound`. Each architecture also passed `leanchecker --fresh`.

| Sealed archive under `trusted/` | SHA-256 |
|---|---|
| `sigalgs-ok-ethlib-c8ebfed/source.tar` | `5ea1425a21e547d0890a922d917569e8412ca367f3f6a35ea8d28f59b8904473` |
| `sigalgs-ok-reference-expected-1b894b1/source.tar` | `06b10be55326f71952ac93fa130131f8bb4c4a557e62492a01f8e396fb7e236e` |
| `sigalgs-ok-expected-23f519e/source.tar` | `586250bc1cbac43d8399bbffd0a87ee3ded06200e6f99a64126527437e9b489c` |
| `sigalgs-ok-expected-91caa2a/source.tar` | `13400aa6f35d9553cbca50b0cce955a8ca3d55b17649436aea157e754c976566` |
| `sigalgs-ok-expected-eeb1aa9/source.tar` | `5681fd5e6451862f8c0d3a3b72788e4c927a183cd786c50caa6d6c82145a465a` |

| Development replay log under `quic-sigalgs-ok-agent/` | SHA-256 |
|---|---|
| `arm-replay-23f519e-b3458ef.log` | `08d99a982fe4a267670d9698f13e7b4f3c3c7bc751b902cea6fa4b08f50b8646` |
| `x86-replay-91caa2a-b588377.log` | `746aca58a539c682820ac30fa8b95c6a7d7228767e74738c0184b22d8b673c6d` |
| `rv-replay-eeb1aa9-45e8bad.log` | `96e34b21b415e46f54204b1a9da9f17ed8d3b4e1598c10f3b42ff6f03cbfab80` |
