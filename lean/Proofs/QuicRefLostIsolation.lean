import Proofs.QuicRefLostLoans

namespace Quic.RefLost.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
variable {p : Buffers} {pr : Profile}

def Buffers.output (p : Buffers) (pr : Profile) : Region := ⟨p.arg pr,8⟩

theorem Geometry.write_valid (g : Geometry pr p) : (p.stackWrite pr).Valid :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) g.stackValid

theorem Geometry.in_stack (g : Geometry pr p) {v : Address} (hit : (p.output pr).Contains v) :
    (p.stackWrite pr).Contains v :=
  ⟨Nat.le_trans g.output_area.1 hit.1,Nat.lt_of_lt_of_le hit.2 g.output_area.2⟩

theorem Geometry.output_data (g : Geometry pr p) : (p.output pr).Disjoint p.ram :=
  fun _ hit st => g.stateApart _ st (stack_in (g.in_stack hit))

theorem Geometry.output_input (g : Geometry pr p) : (p.output pr).Disjoint p.input :=
  fun _ hit arg => g.inputApart _ arg (stack_in (g.in_stack hit))

theorem Geometry.output_separate (g : Geometry pr p) {r : Region}
    (apart : (p.stackRead pr).Disjoint r) : (p.output pr).Disjoint r :=
  fun _ hit code => apart _ (stack_in (g.in_stack hit)) code

theorem Geometry.output_byte (g : Geometry pr p) {i : Nat} (lt : i < 8) :
    (p.output pr).Contains (p.arg pr + BitVec.ofNat 64 i) :=
  offset_in g.output_valid (show inside (p.output pr) (p.arg pr) 8 from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) lt

theorem Geometry.child_valid (g : Geometry pr p) : (Region.mk (p.childSP pr) pr.stack).Valid :=
  Nat.le_trans g.child_area.2 g.write_valid

theorem Geometry.output_child (g : Geometry pr p) :
    (p.output pr).Disjoint ⟨p.childSP pr,pr.stack⟩ := by
  intro v out link
  have left : (p.arg pr).toNat ≤ v.toNat := out.1
  have right : v.toNat < (p.childSP pr).toNat + pr.stack := link.2
  rw [g.arg_nat] at left
  rw [g.child_nat] at right
  omega

theorem Geometry.slot_scope (g : Geometry pr p) {m : HeapAlloc.Bytes}
    (q : Input m p) (ok : q.key.index.toNat < q.key.count.toNat) (d n : Nat)
    (fit : d+n ≤ 352) (pos : 0 < n) :
    inside p.ram (p.state + q.key.slotOffset + BitVec.ofNat 64 d) n := by
  have room := (q.slot_fit ok).1
  have shift : p.state + q.key.slotOffset + BitVec.ofNat 64 d =
      p.state + BitVec.ofNat 64 (q.key.slotOffset.toNat + d) := by
    simp [BitVec.ofNat_add,BitVec.add_assoc]
  rw [shift]
  exact inside_offset g.stateValid (by change q.key.slotOffset.toNat + d + n ≤ p.extent; omega) pos

theorem Geometry.firstWord (g : Geometry pr p) : (Region.mk p.request 8).Valid :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 24) _) g.inputValid

theorem Geometry.firstScope (_g : Geometry pr p) : inside p.input p.request 8 :=
  ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 24) _⟩

theorem Geometry.outFirst (g : Geometry pr p) :
    (p.output pr).Disjoint ⟨p.request,8⟩ := by
  intro v hit arg
  exact g.output_input v hit ⟨arg.1,Nat.lt_of_lt_of_le arg.2 g.firstScope.2⟩

end Quic.RefLost.Registered
