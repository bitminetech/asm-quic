import Proofs.QuicStreamAdvanceTotal
import Expected.QuicStreamAdvanceModel
import Expected.QuicRangesRemoveBaseline
import Proofs.QuicHeapAllocRegion

namespace Quic.StreamAdvance.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)

namespace Remove
export Quic.RangesRemove.Registered (site Caller linkedEntry Linked returnPC)
end Remove

variable {profile : Profile} {p : Buffers} {l d : Load profile} {s : Nat}

def listPtr (p : Buffers) (s : Nat) := p.state + BitVec.ofNat 64 (ranges s)

def listBlock (p : Buffers) (s : Nat) : Region := ⟨listPtr p s,104⟩

def removeOffset : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 92
  | .linuxRV => 62
  | _ => 76

def removeNext (p : Buffers) (profile : Profile) :=
  p.entry + BitVec.ofNat 64 (removeOffset profile + profile.callLength)

def removeBytes (profile : Profile) :=
  let r := Remove.site profile .advance
  r.call ++ r.continuation

theorem remove_positions (caller : l.linkedEntry = (linkMap profile).entry)
    (target : removeLoad l d) (base : l.actualEntry = p.entry) :
    d.actualCall = p.entry + BitVec.ofNat 64 (removeOffset profile) ∧
    d.actualEntry = p.rangesPC profile ∧ Remove.returnPC d = removeNext p profile := by
  obtain ⟨entry,call,slide⟩ := target
  unfold Remove.returnPC removeNext Buffers.rangesPC
  rw [← base, d.entryIdentity, d.callIdentity, entry, call, slide, l.entryIdentity, caller]
  cases profile <;> (simp only [linkMap,removeOffset,Profile.callLength]; bv_omega)

theorem list_inside (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent) :
    inside p.stateRegion (listPtr p s) 104 :=
  inside_offset geo.stateValid (by
    change ranges s + 104 ≤ p.extent
    unfold ranges streamBytes at *
    omega) (by decide)

theorem list_contains (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    {v : Address} (insideList : (listBlock p s).Contains v) : p.stateRegion.Contains v :=
  let bounds := list_inside geo fit
  ⟨Nat.le_trans bounds.1 insideList.1,Nat.lt_of_lt_of_le insideList.2 bounds.2⟩

theorem list_nat (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent) :
    (listPtr p s).toNat = p.state.toNat + ranges s :=
  offset_nat geo.stateValid (w := 104) (by
    change ranges s + 104 ≤ p.extent
    unfold ranges streamBytes at *
    omega) (by decide)

theorem list_aligned (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    (align : s%8=0) : (listPtr p s).toNat % 8 = 0 := by
  rw [list_nat geo fit]
  have := geo.aligned.1
  unfold ranges
  omega

theorem slot_fit {m : Bytes} {h : HeapAlloc.Heap m p.extent} (slot : StreamSlot h s) :
    s + streamBytes ≤ p.extent := Nat.le_trans slot.beforeHeap
      (Nat.le_trans (Nat.le_add_right _ _) h.containsHeap.2)

theorem endpoint {b : Address} (valid : (Region.mk b 104).Valid)
    {cursor : Nat} (bound : cursor < 6) {half : Address} (edge : half = 0 ∨ half = 8) :
    inside ⟨b,104⟩ (b + 8 + BitVec.ofNat 64 (16 * cursor) + half) 8 := by
  rcases edge with rfl | rfl
  · have q := inside_offset valid (d := 8+16*cursor) (w := 8) (by dsimp;omega) (by decide)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at q
    rw [show b + 8 + BitVec.ofNat 64 (16 * cursor) + 0 = b + 8 + BitVec.ofNat 64 (16 * cursor) by bv_omega]
    exact q
  · have q := inside_offset valid (d := 8+16*cursor+8) (w := 8) (by dsimp;omega) (by decide)
    rw [BitVec.ofNat_add, BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at q
    exact q

set_option maxRecDepth 16000 in
theorem remove_link (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    (caller : l.linkedEntry = (linkMap profile).entry) (target : removeLoad l d)
    (base : l.actualEntry = p.entry) {read : Address → BitVec 8}
    (text : readsImage read (p.entry + BitVec.ofNat 64 (removeOffset profile)) (removeBytes profile)) :
    Remove.Linked profile d read (listBlock p s) := by
  have relative := (remove_positions caller target base).1
  have entry : d.linkedEntry = Remove.linkedEntry profile := by
    rw [target.1]; cases profile <;> rfl
  have call : d.linkedCall = Remove.linkedEntry profile -
      BitVec.ofInt 64 (Remove.site profile .advance).displacement := by
    rw [target.2.1]; cases profile <;> rfl
  have disp : d.displacement = BitVec.ofInt 64 (Remove.site profile .advance).displacement := by
    have rel := d.linkedTarget
    rw [call,entry] at rel
    bv_omega
  have room : inside (p.code profile) d.actualCall (removeBytes profile).length := by
    rw [relative]
    exact inside_offset geo.codeValid (by
      change removeOffset profile + (removeBytes profile).length ≤ (fetchImage profile).length
      cases profile <;> decide +kernel) (by cases profile <;> decide)
  refine ⟨.advance,entry,call,disp,Nat.le_trans room.2 geo.codeValid,?_,?_⟩
  · intro v hit member
    exact geo.stateApart (p.code profile) (by simp) _ (list_contains geo fit hit)
      ⟨Nat.le_trans room.1 member.1,Nat.lt_of_lt_of_le member.2 room.2⟩
  · rw [relative]
    exact text

theorem shifted_result (m : Bytes) (s base i : Nat) :
    RangesRemove.byteAfter m (base + ranges s) 0 6 (base+i) =
      RangesRemove.byteAfter (fun j => m (base+j)) (ranges s) 0 6 i := by
  simp only [RangesRemove.byteAfter,RangesRemove.count,RangesRemove.slotAddress,
    Nat.add_assoc,Nat.add_left_cancel_iff,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left]

theorem remove_window {read : Address → BitVec 8} {entry : Address}
    (full : readsImage read entry (fetchImage profile)) :
    readsImage read (entry + BitVec.ofNat 64 (removeOffset profile)) (removeBytes profile) := by
  have sizes : removeOffset profile + (removeBytes profile).length ≤ (fetchImage profile).length := by
    cases profile <;> decide +kernel
  have matchBytes : ∀ j : Fin (removeBytes profile).length,
      (fetchImage profile)[removeOffset profile + j.val]! = (removeBytes profile)[j.val]! := by
    cases profile <;> decide +kernel
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit : removeOffset profile + i < (fetchImage profile).length := by omega
  rw [full _ fit]
  simpa only [getElem!_pos,hi,fit] using congrArg UInt8.toBitVec (matchBytes ⟨i,hi⟩)

theorem list_valid (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent) :
    (listBlock p s).Valid := Nat.le_trans (list_inside geo fit).2 geo.stateValid

theorem list_cell (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent)
    {cursor : Nat} (bound : cursor < 6) {half : Address} (edge : half = 0 ∨ half = 8) :
    inside p.stateRegion (listPtr p s + 8 + BitVec.ofNat 64 (16 * cursor) + half) 8 :=
  let h := endpoint (list_valid geo fit) bound edge
  ⟨Nat.le_trans (list_inside geo fit).1 h.1, Nat.le_trans h.2 (list_inside geo fit).2⟩

theorem list_head (geo : Geometry profile p) (fit : s + streamBytes ≤ p.extent) :
    inside p.stateRegion (listPtr p s) 1 :=
  ⟨(list_inside geo fit).1,Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 104) _) (list_inside geo fit).2⟩

end Quic.StreamAdvance.Registered
