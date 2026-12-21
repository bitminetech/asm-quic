import Proofs.QuicStreamTellNotice
import Expected.QuicStreamTellActionCall

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem actionLinked (p : Profile) : ∀ j : Fin 5,
    let i := actionSite p j
    (callSite i).kind = .action ∧
    (callSite i).entry = Action.Registered.linkedEntry p ∧
    (callSite i).edge.site ∈ Action.Registered.linkedCalls p := by
  cases p <;> decide +kernel

theorem NoticeSite.actionIndex (j : NoticeSite) (p : Profile) :
    j.actionCall.index p = actionSite p j.index := by cases j <;> cases p <;> rfl

theorem NoticeSite.actionKind (j : NoticeSite) : j.actionCall.kind = .action := by
  cases j <;> rfl

variable {p : Profile} {l : Load p} {b : Buffers} {calls : Calls p}

theorem Resolved.action (resolved : Resolved l calls) (i : Fin 5) :
    let h := calls (actionSite p i)
    h.linkedEntry = Action.Registered.linkedEntry p ∧
    h.linkedCall ∈ Action.Registered.linkedCalls p := by
  obtain ⟨_,entry,site⟩ := actionLinked p i
  exact ⟨(resolved _).1.trans entry,by rw [(resolved _).2.1]; exact site⟩

theorem Located.action (loc : Located l calls b) (i : Fin 5) :
    b.child .action = (calls (actionSite p i)).actualEntry := by
  have h := loc.child (actionSite p i)
  rw [(actionLinked p i).1] at h
  exact h

end Quic.StreamTell.Registered
