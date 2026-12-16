import Proofs.QuicDetectLossLeafLink
import Proofs.QuicDetectLossLookup
import Proofs.QuicDetectLossNested
import Expected.QuicDetectLossKids

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

open Quic.Baseline (Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
variable {pr : Profile} {p : Buffers} {l : Load pr} {d : Children l} {mem : Bytes}
variable {v : Address} {i j : Nat}

theorem Geometry.index_area (g : Geometry pr p) : inside (p.stackWrite pr) (p.work pr) 8 :=
  ⟨g.work_area.1,Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 32) _) g.work_area.2⟩

theorem Geometry.index_valid (g : Geometry pr p) : (Region.mk (p.work pr) 8).Valid :=
  Nat.le_trans g.index_area.2 g.write_valid

theorem Geometry.lookup_nat (g : Geometry pr p) :
    (p.lookupOut pr).toNat = (p.work pr).toNat + 8 := by
  have fit : (p.work pr).toNat + 32 ≤ 2^64 := Nat.le_trans g.work_area.2 g.write_valid
  rw [Buffers.lookupOut,BitVec.toNat_add]
  change (_ + 8) % 2^64 = _
  omega

theorem Geometry.lookup_area (g : Geometry pr p) :
    inside (p.stackWrite pr) (p.lookupOut pr) 8 := by
  obtain ⟨lo,hi⟩ := g.work_area
  unfold inside
  rw [g.lookup_nat]
  omega

theorem Geometry.lookup_valid (g : Geometry pr p) : (Region.mk (p.lookupOut pr) 8).Valid :=
  Nat.le_trans g.lookup_area.2 g.write_valid

theorem Geometry.lookup_align (g : Geometry pr p) (al : p.sp.toNat % 16 = pr.stack) :
    (p.lookupOut pr).toNat % 8 = 0 := by
  rw [g.lookup_nat]
  have := g.work_align al
  omega

theorem Geometry.lookup_stack (g : Geometry pr p) (hit : (Region.mk (p.lookupOut pr) 8).Contains v) :
    (p.stackRead pr).Contains v :=
  stack_in ⟨Nat.le_trans g.lookup_area.1 hit.1,Nat.lt_of_lt_of_le hit.2 g.lookup_area.2⟩

theorem Geometry.lookup_separate (g : Geometry pr p) {r : Region}
    (apart : (p.stackRead pr).Disjoint r) : (Region.mk (p.lookupOut pr) 8).Disjoint r :=
  fun _ hit there => apart _ (g.lookup_stack hit) there

theorem Geometry.lookup_byte (g : Geometry pr p) (hi : i < 8) :
    (Region.mk (p.lookupOut pr) 8).Contains (p.lookupOut pr + BitVec.ofNat 64 i) :=
  offset_in g.lookup_valid (show inside (Region.mk (p.lookupOut pr) 8) (p.lookupOut pr) 8 from
    ⟨Nat.le_refl _,Nat.le_refl _⟩) hi

theorem Geometry.lookup_index (g : Geometry pr p) (hi : i < 8) (hj : j < 8) :
    p.lookupOut pr + BitVec.ofNat 64 i ≠ p.work pr + BitVec.ofNat 64 j := by
  intro eq
  have out := (g.lookup_byte hi).1
  rw [eq] at out
  have pos : (p.work pr + BitVec.ofNat 64 j).toNat = (p.work pr).toNat + j :=
    offset_nat g.index_valid (show j+1 ≤ 8 by omega) (by decide : 0 < 1)
  change (p.lookupOut pr).toNat ≤ _ at out
  rw [g.lookup_nat,pos] at out
  omega

theorem Geometry.lookup_link (g : Geometry pr p) (hi : i < 8) (hj : j < pr.stack) :
    p.lookupOut pr + BitVec.ofNat 64 i ≠ p.childSP pr + BitVec.ofNat 64 j := by
  intro eq
  have out := (g.lookup_byte hi).1
  rw [eq] at out
  have pos : (p.childSP pr + BitVec.ofNat 64 j).toNat = (p.childSP pr).toNat + j :=
    offset_nat g.child_valid (show j+1 ≤ pr.stack by omega) (by decide : 0 < 1)
  change (p.lookupOut pr).toNat ≤ _ at out
  rw [g.lookup_nat,g.work_nat,pos] at out
  have := g.child_nat
  omega

theorem Input.conn_valid (a : Input mem p) (g : Geometry pr p) :
    (Region.mk (ptrConn mem p) 2216).Valid :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 2216 ≤ 2520) _)
    (Nat.le_trans (a.connArea g).2 g.stateValid)

theorem Input.conn_align (a : Input mem p) (g : Geometry pr p) : (ptrConn mem p).toNat % 8 = 0 := by
  have al := (a.connField 0 (by decide) (by decide)).aligned g
  simpa using al

theorem Input.lookup_conn (a : Input mem p) (g : Geometry pr p) (hi : i < 8) (hj : j < 2216) :
    p.lookupOut pr + BitVec.ofNat 64 i ≠ ptrConn mem p + BitVec.ofNat 64 j := by
  intro eq
  have out := g.lookup_stack (g.lookup_byte hi)
  rw [eq] at out
  exact g.stateApart _ (offset_in g.stateValid (a.connArea g) (show j < 2520 by omega)) out

theorem Bound.lookup_call (h : Bound d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr)) :
    let r := Region.mk (d.load .record).actualCall (RecordAt.Registered.callExtent pr)
    r.Valid ∧ (Region.mk (p.lookupOut pr) 8).Disjoint r := by
  have covered := h.covered g .record im _ (recordFacts pr).2.2
  have size : (recordBlock pr).2.length = RecordAt.Registered.callExtent pr := by cases pr <;> rfl
  dsimp only at covered ⊢
  rw [size] at covered
  rw [(d.load .record).callIdentity,d.call]
  exact ⟨covered.1,g.lookup_separate covered.2.2.1⟩

end Quic.DetectLoss.Registered
