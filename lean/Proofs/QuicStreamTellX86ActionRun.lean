import Proofs.QuicStreamTellActionLink
import Proofs.QuicActionX86_64Equal
import Expected.QuicStreamTellX86ActionCall


namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os} {s t : Cpu} {i : Fin 5} {es : ActionLog}

theorem actionRoute (rest : Children Cpu) (pc : engine.pc s = some (a.b.child .action))
    (entry : Action.X86_64.Entry (actionOS os) (actionLoad os (a.calls (actionSite os.profile i))) (actionInput a s))
    (run : Action.X86_64.Executes (actionLoad os (a.calls (actionSite os.profile i))).actualEntry (Action.Registered.continuation (actionLoad os (a.calls (actionSite os.profile i))))
      (actionInput a s) es s t) :
    Route engine os.profile a.b (actionChildren a rest) [.nested .action (.inl es)] s t := by
  have actual : throughAction a s t es := by
    unfold throughAction
    have start : s.rip = (actionLoad os (a.calls (actionSite os.profile i))).actualEntry := entry.pc
    have ret : s.mem.readSize .q s.regs.rsp = Action.Registered.continuation (actionLoad os (a.calls (actionSite os.profile i))) := entry.returnRead
    rw [start,ret]
    exact run
  refine .call .action (Call.openAction.present _) pc ⟨es,actual⟩ ⟨i,entry,actual⟩ ?_
  intro u other
  change ∃ fs, throughAction a s u fs at other
  obtain ⟨_,step⟩ := other
  exact (Action.X86_64.Executes.unique actual step).2

end Quic.StreamTell.X86_64
