import Proofs.QuicStreamAckedRelocate
import Expected.QuicRangesAddImages

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.StreamAdvance
open Quic.RangesAdd (readWord active entryAt Interval plan Splice wellFormed)
open Quic.RangesRemove (count slotAddress)
open Quic.Put24.Contract (Profile Load)

variable {m u v : Bytes} {p : Buffers} {s : Nat} {r : Interval} {xs : List Interval}
variable {pr : Profile} {l : Load pr}

def Buffers.listPtr (p : Buffers) (s : Nat) := p.state + BitVec.ofNat 64 s + 200

def addLayout (p : Buffers) (s : Nat) (l : Load pr) : RangesAdd.Registered.Layout :=
  ⟨p.listPtr s,p.arg pr,p.childSP pr,l.actualEntry,continuation l⟩

structure Handoff (pr : Profile) (p : Buffers) (s : Nat) (u m : Bytes) (r : Interval)
    (xs : List Interval) : Prop where
  geometry : Geometry pr p
  fit : s+352 ≤ p.extent
  aligned : s%8 = 0
  args : RangesAdd.requestAt u (p.arg pr).toNat = ⟨r,6⟩
  view : View p (stateBytes u p) m
  entries : pending s m = xs
  order : wellFormed xs
  size : xs.length ≤ 6
  valid : r.start ≤ r.stop

namespace Handoff

variable (h : Handoff pr p s u m r xs)
include h

theorem listBase : (p.listPtr s).toNat = p.state.toNat + ranges s := by
  have eq : p.listPtr s = p.state + BitVec.ofNat 64 (ranges s) := by
    unfold Buffers.listPtr ranges
    rw [BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [eq]
  exact Quic.HeapAlloc.Registered.offset_nat h.geometry.stateValid
    (by change s+200+104 ≤ p.extent; have := h.fit; omega) (by decide : 0 < 104)

theorem length : count m (ranges s) = xs.length := by rw [← size_pending,h.entries]

theorem same : pending s (stateBytes u p) = xs := by
  have fit := h.fit
  rw [h.view.samePending (by omega : s+304 ≤ p.extent) (by rw [h.length]; exact h.size),h.entries]

theorem intervals : active u (p.listPtr s).toNat = xs := by
  rw [h.listBase,absolute_active]
  exact h.same

theorem countEq : count u (p.listPtr s).toNat = xs.length := by
  rw [← h.intervals]
  simp only [active,List.length_map,List.length_range]

theorem listSize (l : Load pr) :
    RangesAdd.Registered.listBytes u (addLayout p s l) = 104 := by
  unfold RangesAdd.Registered.listBytes
  simp only [addLayout,h.args]
  decide

theorem status :
    (RangesAdd.reference u (p.listPtr s).toNat (p.arg pr).toNat).1 = (plan xs ⟨r,6⟩).1 := by
  simp only [RangesAdd.reference,h.args,h.intervals]

theorem output :
    View p (stateBytes (RangesAdd.reference u (p.listPtr s).toNat (p.arg pr).toNat).2 p)
      (add m s r) := by
  have fit := h.fit
  have raw : stateBytes (RangesAdd.reference u (p.listPtr s).toNat (p.arg pr).toNat).2 p =
      add (stateBytes u p) s r := by
    simp only [RangesAdd.reference,h.args,h.intervals,add,h.same]
    rw [h.listBase]
    cases (plan xs ⟨r,6⟩).2 with
    | none => rfl
    | some op => exact absolute_splice u p op (ranges s) (count (stateBytes u p) (ranges s))
  rw [raw]
  exact h.view.add (by omega) h.entries h.order h.size h.valid

theorem rejected (reject : (plan xs ⟨r,6⟩).1 = 1) : add m s r = m := by
  unfold add
  rw [h.entries,rejected_plan reject]

end Handoff
end Quic.StreamAcked.Registered
