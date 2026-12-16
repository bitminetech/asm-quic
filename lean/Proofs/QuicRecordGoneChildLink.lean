import Proofs.QuicRecordGoneNested
import Expected.QuicRecordGoneKids

namespace Quic.RecordGone.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

def ackSetup (pr : Profile) :=
  let b := RefAcked.Registered.linkMap pr
  b.setup ++ [(b.caller.site,b.caller.call ++ b.caller.next)]

theorem ackFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.ack.target pr) = (RefAcked.Registered.linkMap pr).entry ∧
    (Site.ack.edge pr).site = (RefAcked.Registered.linkMap pr).caller.site ∧
    (ackSetup pr).all (partOf pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,by decide +kernel⟩

theorem Bound.ack_incoming (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    RefAcked.Registered.callerBinding (d.load .ack) (ackBuffers p d) read := by
  obtain ⟨dest,site,bytes⟩ := ackFacts pr
  refine ⟨(d.destination _).trans dest,(d.call _).trans site,?_⟩
  intro op member
  have covered := List.all_eq_true.mp bytes op member
  obtain ⟨v,arena,stack,exactBytes⟩ := h.covered g .ack im op covered
  have loan := ackLoan g
  exact ⟨v,arena,fun _ x => stack _ (stack_in (loan.arg_mem x)),
    fun _ x => stack _ (stack_in (loan.stack_mem x)),exactBytes⟩

theorem Bound.ack_geometry (h : Bound d p) (g : Geometry pr p)
    (align : p.sp.toNat % 16 = pr.stack) (installed : Installed pr p ((ackBuffers p d).code pr)) :
    RefAcked.Registered.Geometry pr (ackBuffers p d) := by
  have loan := ackLoan g
  refine ⟨⟨g.aligned.1,g.arg_align align⟩,loan.depth,g.stateValid,loan.validArg,loan.validStack,
    installed.valid,fun _ x y => g.stateApart _ x (stack_in (loan.arg_mem y)),
    fun _ x y => g.stateApart _ x (stack_in (loan.stack_mem y)),loan.separate,?_,
    installed.caller _ (h.within .ack)⟩
  intro r mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact installed.arena
  · exact fun _ x => installed.stack _ (stack_in (loan.arg_mem x))
  · exact fun _ x => installed.stack _ (stack_in (loan.stack_mem x))

def lossSetup (pr : Profile) :=
  let b := RefLost.Registered.linkMap pr
  b.setup ++ [(b.caller.site,b.caller.call ++ b.caller.next)]

theorem lossFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.loss.target pr) = (RefLost.Registered.linkMap pr).entry ∧
    (Site.loss.edge pr).site = (RefLost.Registered.linkMap pr).caller.site ∧
    (lossSetup pr).all (partOf pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,by decide +kernel⟩

theorem Bound.loss_incoming (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    RefLost.Registered.callerBinding (d.load .loss) (lossBuffers p d) read := by
  obtain ⟨dest,site,bytes⟩ := lossFacts pr
  refine ⟨(d.destination _).trans dest,(d.call _).trans site,?_⟩
  intro op member
  have covered := List.all_eq_true.mp bytes op member
  obtain ⟨v,arena,stack,exactBytes⟩ := h.covered g .loss im op covered
  have loan := lossLoan g
  exact ⟨v,arena,fun _ x => stack _ (stack_in (loan.arg_mem x)),
    fun _ x => stack _ (stack_in (loan.stack_mem x)),exactBytes⟩

theorem Bound.loss_geometry (h : Bound d p) (g : Geometry pr p)
    (align : p.sp.toNat % 16 = pr.stack) (installed : Installed pr p ((lossBuffers p d).code pr)) :
    RefLost.Registered.Geometry pr (lossBuffers p d) := by
  have loan := lossLoan g
  refine ⟨⟨g.aligned.1,g.arg_align align⟩,loan.depth,g.stateValid,loan.validArg,loan.validStack,
    installed.valid,fun _ x y => g.stateApart _ x (stack_in (loan.arg_mem y)),
    fun _ x y => g.stateApart _ x (stack_in (loan.stack_mem y)),loan.separate,?_,
    installed.caller _ (h.within .loss)⟩
  intro r mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact installed.arena
  · exact fun _ x => installed.stack _ (stack_in (loan.arg_mem x))
  · exact fun _ x => installed.stack _ (stack_in (loan.stack_mem x))

end Quic.RecordGone.Registered