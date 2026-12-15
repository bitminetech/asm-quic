import Proofs.QuicV2RISCV64Sites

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

theorem observedPC {e : TraceEvent} {b : Address} (obs : observeAt b m = some e) :
    m.regs.get? .PC = some e.1 := by
  unfold observeAt at obs
  cases pc : m.regs.get? .PC with
  | none => simp [pc] at obs
  | some v =>
    simp only [pc,bind,Option.bind,pure] at obs
    split at obs <;> (try split at obs) <;> cases obs <;> rfl

end Quic.V2.RISCV64
