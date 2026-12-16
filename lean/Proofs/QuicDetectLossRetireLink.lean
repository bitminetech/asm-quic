import Proofs.QuicDetectLossNested
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

def retireSite (pr : Profile) :=
  (RecordGone.Registered.linkMap pr).incoming[1]?.getD ([],⟨0,[],[]⟩)

def retireSetup (pr : Profile) :=
  let q := retireSite pr
  q.1 ++ [(q.2.site,q.2.call ++ q.2.next)]

theorem retireFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.retire.target pr) =
      (RecordGone.Registered.linkMap pr).entry ∧
    (Site.retire.edge pr).site = (retireSite pr).2.site ∧
    retireSite pr ∈ (RecordGone.Registered.linkMap pr).incoming ∧
    (retireSetup pr).all (partOf pr) = true := by
  cases pr <;> exact ⟨rfl,rfl,List.mem_cons_of_mem _ List.mem_cons_self,by decide +kernel⟩

theorem Bound.retire_incoming (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    RecordGone.Registered.callerBinding (d.load .retire) (retireBuffers p d) read := by
  obtain ⟨dest,site,member,bytes⟩ := retireFacts pr
  refine ⟨(d.destination _).trans dest,retireSite pr,member,(d.call _).trans site,?_⟩
  intro op inside
  have covered := List.all_eq_true.mp bytes op inside
  obtain ⟨v,arena,stack,exactBytes⟩ := h.covered g .retire im op covered
  have loan := retireLoan g
  exact ⟨v,arena,fun _ x => stack _ (stack_in (loan.arg_mem x)),
    fun _ x => stack _ (stack_in (loan.stack_mem x)),exactBytes⟩

theorem Bound.retire_geometry (h : Bound d p) (g : Geometry pr p)
    (align : p.sp.toNat % 16 = pr.stack) (installed : Installed pr p ((retireBuffers p d).code pr)) :
    RecordGone.Registered.Geometry pr (retireBuffers p d) := by
  have loan := retireLoan g
  refine ⟨⟨g.aligned.1,g.work_align align⟩,loan.depth,g.stateValid,loan.validArg,loan.validStack,
    installed.valid,fun _ x y => g.stateApart _ x (stack_in (loan.arg_mem y)),
    fun _ x y => g.stateApart _ x (stack_in (loan.stack_mem y)),loan.separate,?_,
    installed.caller _ (h.within .retire)⟩
  intro r mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact installed.arena
  · exact fun _ x => installed.stack _ (stack_in (loan.arg_mem x))
  · exact fun _ x => installed.stack _ (stack_in (loan.stack_mem x))

end Quic.DetectLoss.Registered
