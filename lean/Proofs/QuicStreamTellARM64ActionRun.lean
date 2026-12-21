import Proofs.QuicStreamTellActionLink
import Proofs.QuicActionARM64Call
import Expected.QuicStreamTellARM64ActionCall


namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os} {s t : Arm64.State} {i : Fin 5} {es : ActionLog}

theorem actionRoute (rest : Children Arm64.State) (pc : engine.pc s = some (a.b.child .action))
    (entry : Action.ARM64.Entry (actionOS os) (actionLoad os (a.calls (actionSite os.profile i))) (actionInput a s))
    (run : Action.ARM64.Executes (actionLoad os (a.calls (actionSite os.profile i))).actualEntry (Action.Registered.continuation (actionLoad os (a.calls (actionSite os.profile i))))
      es s t) :
    Route engine os.profile a.b (actionChildren a rest) [.nested .action (.inl es)] s t := by
  have actual : throughAction a s t es := by
    unfold throughAction
    have start : s.pc = (actionLoad os (a.calls (actionSite os.profile i))).actualEntry := entry.pc
    have ret : s.readReg64 .lr = Action.Registered.continuation (actionLoad os (a.calls (actionSite os.profile i))) := entry.x30
    rw [start,ret]
    exact run
  refine .call .action (Call.openAction.present _) pc ⟨es,actual⟩ ⟨i,entry,actual⟩ ?_
  intro u other
  change ∃ fs, throughAction a s u fs at other
  obtain ⟨_,step⟩ := other
  exact (Action.ARM64.Executes.unique actual step).2

end Quic.StreamTell.ARM64
