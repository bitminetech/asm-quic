import Proofs.QuicHandshakeCompleteBinding
import Proofs.QuicHandshakeCompleteLoans
import Expected.QuicHandshakeCompleteDiscard
import Proofs.QuicDiscardSpaceBorrow

namespace Quic.HandshakeComplete.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

theorem Geometry.request_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.arg pr) 16 :=
  g.in_frame (by cases pr <;> decide) (by decide)

theorem Geometry.borrow (g : Geometry pr p) (d : Children l) :
    Quic.DiscardSpace.Registered.Borrow pr (discardBuffers p d) (p.stackWrite pr) (p.frameBase pr) := by
  refine ⟨?_,g.child_nat,g.request_area,?_,?_,fun _ st sp => g.stateApart _ st (stack_in sp)⟩
  · have room := g.space
    rw [g.stack_nat,g.frame_nat]
    unfold totalSize at room ⊢
    omega
  · change _ ≤ (p.arg pr).toNat
    rw [g.arg_nat]
    omega
  · exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) g.stackValid

theorem Bound.discard_geometry (h : Bound d p) (g : Geometry pr p)
    (align : p.sp.toNat % 16 = pr.stack) (t : DiscardText p d) :
    Quic.DiscardSpace.Registered.Geometry pr (discardBuffers p d) :=
  (g.borrow d).geom g.stateValid ⟨g.aligned.1,g.arg_align align⟩ t.valid t.state
    (fun _ sp => t.stack _ (stack_in sp)) (t.separate _ (h.within .discard))

def discardEdge (pr : Profile) :=
  ((Quic.DiscardSpace.Registered.linkMap pr).incoming[0]?).getD ([],⟨0,[],[]⟩)

theorem discardFacts (pr : Profile) :
    (linkMap pr).entry + BitVec.ofNat 64 (Site.discard.target pr) =
      (Quic.DiscardSpace.Registered.linkMap pr).entry ∧
    (Site.discard.edge pr).site = (discardEdge pr).2.site ∧
    discardEdge pr ∈ (Quic.DiscardSpace.Registered.linkMap pr).incoming ∧
    ((discardEdge pr).1 ++ [((discardEdge pr).2.site,
      (discardEdge pr).2.call ++ (discardEdge pr).2.next)]).all (partOf pr) = true := by
  cases pr <;> refine ⟨rfl,rfl,?_,by decide +kernel⟩
  all_goals repeat' first | exact List.mem_cons_self | apply List.mem_cons_of_mem

theorem Bound.discard_binding (h : Bound d p) (g : Geometry pr p)
    {read} (text : readsImage read p.entry (fetchImage pr)) :
    Quic.DiscardSpace.Registered.callerBinding (d.load .discard) (discardBuffers p d) read := by
  obtain ⟨entry,site,mem,ops⟩ := discardFacts pr
  refine ⟨(d.destination .discard).trans entry,discardEdge pr,mem,
    (d.call .discard).trans site,?_⟩
  intro op hit
  obtain ⟨valid,st,sp,exactBytes⟩ := h.covered g .discard text op (List.all_eq_true.mp ops _ hit)
  have b := g.borrow d
  exact ⟨valid,st,fun _ arg => sp _ (stack_in (b.input_in arg)),
    fun _ stack => sp _ (stack_in (b.stack_in stack)),exactBytes⟩

end Quic.HandshakeComplete.Registered
