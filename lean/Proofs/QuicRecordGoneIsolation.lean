import Proofs.QuicRecordGoneLoans
import Proofs.QuicRecordGoneView

namespace Quic.RecordGone.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
variable {p : Buffers} {pr : Profile}

def Buffers.outputRegion (p : Buffers) (pr : Profile) : Region := ⟨p.output pr,8⟩

theorem Geometry.write_valid (g : Geometry pr p) : (p.stackWrite pr).Valid :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) g.stackValid

theorem Geometry.in_stack (g : Geometry pr p) {v : Address} (hit : (p.outputRegion pr).Contains v) :
    (p.stackWrite pr).Contains v :=
  ⟨Nat.le_trans g.output_area.1 hit.1,Nat.lt_of_lt_of_le hit.2 g.output_area.2⟩

theorem Geometry.output_data (g : Geometry pr p) : (p.outputRegion pr).Disjoint p.ram :=
  fun _ hit st => g.stateApart _ st (stack_in (g.in_stack hit))

theorem Geometry.output_input (g : Geometry pr p) : (p.outputRegion pr).Disjoint p.input :=
  fun _ hit arg => g.inputApart _ arg (stack_in (g.in_stack hit))

theorem Geometry.output_separate (g : Geometry pr p) {r : Region}
    (apart : (p.stackRead pr).Disjoint r) : (p.outputRegion pr).Disjoint r :=
  fun _ hit code => apart _ (stack_in (g.in_stack hit)) code

theorem Geometry.output_byte (g : Geometry pr p) {i : Nat} (lt : i < 8) :
    (p.outputRegion pr).Contains (p.output pr + BitVec.ofNat 64 i) :=
  offset_in g.output_valid (show inside (p.outputRegion pr) (p.output pr) 8 from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) lt

theorem Geometry.child_valid (g : Geometry pr p) : (Region.mk (p.childSP pr) pr.stack).Valid :=
  Nat.le_trans g.child_area.2 g.write_valid

theorem Geometry.output_child (g : Geometry pr p) :
    (p.outputRegion pr).Disjoint ⟨p.childSP pr,pr.stack⟩ := by
  intro v out link
  have left : (p.output pr).toNat ≤ v.toNat := out.1
  have right : v.toNat < (p.childSP pr).toNat + pr.stack := link.2
  rw [g.output_nat,g.arg_nat] at left
  rw [g.child_nat] at right
  omega


end Quic.RecordGone.Registered