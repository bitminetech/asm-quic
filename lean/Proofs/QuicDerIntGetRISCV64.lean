import Proofs.QuicDerIntGetRISCV64Output
import Proofs.QuicDerIntGetRISCV64Prefix

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

theorem witness {l s} (h : Loaded l s) : ∃ t, Witness h t :=
  witnessFromPrefix h (verifyPrefix h)

theorem linux_equal : LinuxExpected :=
  complete (fun _ _ h => witness h)

end Quic.DerIntGet.RISCV64
