import Expected.QuicRefAckedChild
import Proofs.QuicRefAckedBinding
import Proofs.QuicRefAckedLoans

namespace Quic.RefAcked.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {n : Nat}

namespace Geometry
variable (g : Geometry pr p)
include g

theorem child_space : StreamAcked.Registered.totalSize pr ≤ (p.childSP pr).toNat := by
  have h := g.child_nat
  have b := g.frame_nat
  have f := g.space
  unfold totalSize at f
  omega

theorem child_bottom (d : Children l) :
    ((streamBuffers d p).stackWrite pr).base.toNat = (p.stackWrite pr).base.toNat := by
  let n := StreamAcked.Registered.totalSize pr
  have ok : n ≤ (p.childSP pr).toNat := g.child_space
  have eq : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt ok (p.childSP pr).isLt)]
  change (p.childSP pr - BitVec.ofNat 64 n).toNat = _
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ (p.childSP pr).toNat; rwa [eq]),eq,g.stack_nat]
  have h := g.child_nat
  have b := g.frame_nat
  unfold totalSize
  omega

theorem child_top (d : Children l) :
    ((streamBuffers d p).stackRead pr).base.toNat + ((streamBuffers d p).stackRead pr).size =
      (p.frameBase pr).toNat := by
  change ((streamBuffers d p).stackWrite pr).base.toNat +
    (StreamAcked.Registered.totalSize pr + pr.stack) = _
  rw [g.child_bottom,g.stack_nat,g.frame_nat]
  have f := g.space
  unfold totalSize at *
  omega

theorem child_read (h : inside ((streamBuffers d p).stackRead pr) v n) :
    inside (p.stackWrite pr) v n := by
  have hi := h.2
  rw [g.child_top] at hi
  refine ⟨by rw [← g.child_bottom d];exact h.1,Nat.le_trans hi ?_⟩
  change _ ≤ _ + totalSize pr
  rw [g.stack_nat,g.frame_nat]
  omega

theorem child_write (h : inside ((streamBuffers d p).stackWrite pr) v n) :
    inside (p.stackWrite pr) v n :=
  g.child_read (d := d) ⟨h.1,Nat.le_trans h.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem child_stack (h : ((streamBuffers d p).stackRead pr).Contains v) :
    (p.stackRead pr).Contains v := by
  have inc := g.stack_read (g.child_read (d := d) (n := 1) (v := v) ⟨h.1,h.2⟩)
  exact inc

theorem arg_read (h : inside (Region.mk (p.arg pr) 32) v n) :
    inside (p.stackWrite pr) v n :=
  ⟨Nat.le_trans g.arg_area.1 h.1,Nat.le_trans h.2 g.arg_area.2⟩

theorem arg_stack (h : (Region.mk (p.arg pr) 32).Contains v) :
    (p.stackRead pr).Contains v :=
  g.stack_read (g.arg_read (v := v) (n := 1) ⟨h.1,h.2⟩)

theorem arg_valid : (Region.mk (p.arg pr) 32).Valid :=
  Nat.le_trans (g.stack_read g.arg_area).2 g.stackValid

theorem stream (b : Bound d p) (c : StreamCode d p) (align : p.sp.toNat % 16 = pr.stack) :
    StreamAcked.Registered.Geometry pr (streamBuffers d p) := by
  refine ⟨⟨g.aligned.1,g.arg_align align⟩,g.child_space,g.stateValid,g.arg_valid,?_,c.valid,
    fun v x y => g.stateApart v x (g.arg_stack y),
    fun v x y => g.stateApart v x (g.child_stack y),?_,?_,
    c.separate _ (b.within .stream)⟩
  · unfold Region.Valid
    rw [g.child_top]
    exact Nat.le_of_lt (p.frameBase pr).isLt
  · intro v x y
    have lo : (p.arg pr).toNat ≤ v.toNat := x.1
    rw [g.arg_nat] at lo
    have hi := y.2
    rw [g.child_top] at hi
    omega
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact c.state
    · exact fun v x => c.stack v (g.arg_stack x)
    · exact fun v x => c.stack v (g.child_stack x)

end Geometry

theorem Bound.stream_linked (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (image pr)) :
    StreamAcked.Registered.callerBinding (d.load .stream) (streamBuffers d p) read := by
  obtain ⟨entry,site,ok⟩ := streamFacts pr
  refine ⟨(d.destination _).trans entry,(d.call _).trans site,?_⟩
  intro op mem
  obtain ⟨valid,ram,stack,bytes⟩ := h.covered g .stream im op (List.all_eq_true.mp ok op mem)
  exact ⟨valid,ram,fun v x => stack v (g.arg_stack x),
    fun v x => stack v (g.child_stack x),bytes⟩

end Quic.RefAcked.Registered
