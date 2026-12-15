import Proofs.QuicV2RISCV64Observation

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}
open Quic.Vget.RISCV64 (Fetched expectedTrace Context available selectedWidth observeAt)

theorem advanceAt {p : Address} (pc : m.regs.get? .PC = some p) :
    advance g m =
      match (retireFetched (if (p-g.base).toNat < 28 then executePrologue else
          if (p-g.base).toNat < 156 then executeBody else
          if (p-g.base).toNat < 186 then executeRestore else Quic.Vget.RISCV64.executeSite)).run m with
      | .ok true u => some u
      | _ => none := by
  unfold advance
  rw [pc]
  rfl

end Quic.V2.RISCV64
