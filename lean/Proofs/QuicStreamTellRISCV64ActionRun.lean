import Proofs.QuicStreamTellActionLink
import Proofs.QuicActionRISCV64Success
import Expected.QuicStreamTellRISCV64ActionCall


noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {s t : RAMMachine} {i : Fin 5} {es : ActionLog}

theorem actionRoute (rest : Children RAMMachine) (pc : engine.pc s = some (a.b.child .action))
    (entry : Action.RISCV64.Entry (a.calls (actionSite .linuxRV i)) (actionInput a s))
    (run : Action.RISCV64.Executes (Action.Registered.continuation (a.calls (actionSite .linuxRV i)))
      es s t) :
    Route engine .linuxRV a.b (actionChildren a rest) [.nested .action (.inl es)] s t := by
  have actual : throughAction a s t es := by
    unfold throughAction
    have ret : s.regs.get? .x1 = some (Action.Registered.continuation (a.calls (actionSite .linuxRV i))) := entry.link
    rw [ret]
    exact run
  refine .call .action (Call.openAction.present _) pc ⟨es,actual⟩ ⟨i,entry,actual⟩ ?_
  intro u other
  change ∃ fs, throughAction a s u fs at other
  obtain ⟨_,step⟩ := other
  exact (Action.RISCV64.Executes.unique actual step).2

end Quic.StreamTell.RISCV64
