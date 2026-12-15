# Persistent congestion

The [reference](../../lean/Reference/QuicPersistentCongestion.lean)
defines eligible pairs in the connection-wide packet history. The
[summary theorem](../../lean/Proofs/QuicPersistentCongestionReference.lean)
proves the maximum eligible send-time difference fits a word and yields
the same decision as the existential test. The caller `quic_detect_loss`
owns the obligation to supply that exact value, including observations
from every packet number space. Its history maintenance and summary
production require separate verification.

The [arithmetic proof](../../lean/Proofs/QuicPersistentCongestionArithmetic.lean)
relates the machine overflow branches to the unbounded duration.
At equality the connection remains unchanged. A strictly longer span
reduces the window to 2400 bytes, clears the recovery start and sets
minimum RTT to the latest sample. The status is always zero.

The [shared baseline](../../lean/Expected/QuicPersistentCongestionBaseline.lean)
covers the access permissions, observation traces and write set. Each
target imports only its own ISA execution model. The [linked checker](../../tests/verification/check_transport_leaves.py)
binds the instruction boundaries, direct caller setup and continuation
and the extra halfword fetched on RV64. The common loader slide preserves
the direct call target. Earlier [development evidence](../models/quic-persistent-congestion.md)
records the original stand-alone measurements.

| Execution proof | Profiles | Maximum retirements | Stack including return |
|---|---|---:|---:|
| [x86-64](../../lean/Proofs/QuicPersistentCongestionX86_64Equal.lean) | Linux, macOS, Windows | 25 | 8 bytes |
| [ARM64](../../lean/Proofs/QuicPersistentCongestionARM64Equal.lean) | Linux, macOS, Windows | 27 | 0 bytes |
| [RV64](../../lean/Proofs/QuicPersistentCongestionRISCV64Equal.lean) | Linux | 39 | 0 bytes |

The caller lends an exclusive connection and stable, disjoint span word.
The platform supplies ordinary RAM and executable mappings without races
or conflicting aliases. There are no calls or pending effects. The trace
depends on public linkage, addresses and comparison outcomes. The latest
RTT reaches the minimum RTT field only on collapse. The caller controls
invocation timing and release of recovery data. Timing assumes fixed
instruction costs and public address-dependent memory costs.

The [runtime vectors](../../tests/runner/persistent_congestion_vectors.c)
compute the duration in 128 bits. They exercise the variance floor,
threshold equality, adjacent spans and all intermediate overflow cases,
and compare the complete connection buffer and guard words.
