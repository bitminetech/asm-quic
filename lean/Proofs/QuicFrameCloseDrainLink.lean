import Proofs.QuicFrameCloseDrainSpace
namespace Quic.FrameClose.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.ConnDrain.Linked (LoadedCall sites)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {p : Profile} {b : Buffers} {l : Load p} {c : Calls p}

def drainOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 104
  | .linuxRV => 82
  | _ => 79

theorem drainCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.drain.callPC = b.entry + BitVec.ofNat 64 (drainOff p) := by
  have h : (linkMap p).drain.site = (linkMap p).entry + BitVec.ofNat 64 (drainOff p) := by
    cases p <;> decide +kernel
  rw [ConnDrain.Linked.Load.callPC,e.entry,l.entryIdentity,link,r.site,r.slide,h]
  ac_rfl

theorem drainWindow (p : Profile) (i : ConnDrain.Linked.Incoming)
    (selected : i ∈ (sites (timerProfile p)).callers) (edge : i.callPC = (linkMap p).drain.site) :
    i.call ++ i.continuation =
      ((fetchImage p).drop (drainOff p)).take (i.call ++ i.continuation).length := by
  cases p <;> simp only [timerProfile,sites,List.mem_cons,List.not_mem_nil,or_false] at selected <;>
    rcases selected with rfl|rfl <;> first | exact absurd edge (by decide +kernel) | decide +kernel

theorem drainBinding {read : Address → BitVec 8} (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry)
    (image : readsImage read b.entry (fetchImage p)) : LoadedCall c.drain read := by
  change readsImage read c.drain.callPC _
  rw [drainCall e r link]
  exact imageWindow image (drainWindow p _ c.drain.selected r.site)

theorem drainResumeInside (g : Geometry p b) :
    (b.code p).Contains (b.drainRet p) := by
  have site : ∀ d, d < (fetchImage p).length →
      (b.code p).Contains (b.entry + BitVec.ofNat 64 d) :=
    fun _ h => g.site h
  unfold Buffers.drainRet
  apply site
  cases p <;> decide +kernel

end Quic.FrameClose.Registered
