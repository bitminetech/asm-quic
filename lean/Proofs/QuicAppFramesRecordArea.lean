import Expected.QuicAppFramesRecordCall
import Proofs.QuicAppFramesWire
import Proofs.QuicAppFramesGateInput

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (subinside submem)
open Quic.StreamRead (address)

open Quic.StreamFrame.Registered (address_add)

theorem addrDistinct {v u : Address} {n m : Nat} (a : (Region.mk v n).Valid)
    (b : (Region.mk u m).Valid) (dis : (Region.mk v n).Disjoint ⟨u,m⟩)
    (i j : Nat) (hi : i < n) (hj : j < m) :
    v + BitVec.ofNat 64 i ≠ u + BitVec.ofNat 64 j := by
  intro eq
  have h := inside_offset a (d := i) (w := 1) hi (by decide)
  have f := inside_offset b (d := j) (w := 1) hj (by decide)
  rw [eq] at h
  exact dis (u + BitVec.ofNat 64 j) (submem h (by simp [Region.Contains])) (submem f (by simp [Region.Contains]))

variable {p : Profile} {b : Buffers} {count : UInt64} {v : Address}

/-- PATH_RESPONSE consumes no recovery slot. -/
inductive Recorded where
  | done | retire | data | streams
  deriving DecidableEq

def Recorded.control : Recorded → Control
  | .done => .done
  | .retire => .retire
  | .data => .data
  | .streams => .streams

def recordCall : Recorded → Call
  | .done => .doneRecord
  | .retire => .retireRecord
  | .data => .dataRecord
  | .streams => .streamsRecord

theorem recordKind (c : Recorded) : (recordCall c).kind = .record := by cases c <;> rfl

theorem Geometry.usedRange (g : Geometry p b) : inside b.record (b.packet+48) 8 :=
  inside_offset g.record (d := 48) (by change 48+8 ≤ 160;decide) (by decide)

theorem recordLocation (b : Buffers) (count : UInt64) :
    b.packet + (count.toBitVec <<< 4) + 64 = refAddress b count := by
  unfold refAddress address AddRef.slotOffset AddRef.refsOffset AddRef.refSize
  rw [BitVec.add_assoc,BitVec.add_comm _ (64 : Address)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,Nat.mul_comm]

theorem slotBound (gate : count.toNat < AddRef.capacity) : AddRef.slotOffset count.toNat + 16 ≤ 160 := by
  have h : count.toNat < 6 := gate
  unfold AddRef.slotOffset AddRef.refsOffset AddRef.refSize
  omega

theorem recordHigh (b : Buffers) (count : UInt64) :
    refAddress b count + 8 = address b.packet (AddRef.slotOffset count.toNat+8) := address_add _ _ _

theorem Geometry.slotLow (g : Geometry p b) (gate : count.toNat < AddRef.capacity) :
    inside b.record (refAddress b count) 8 :=
  inside_offset g.record (d := AddRef.slotOffset count.toNat) (w := 8)
    (by change AddRef.slotOffset count.toNat + 8 ≤ 160;have := slotBound gate;omega) (by decide)

theorem Geometry.slotHigh (g : Geometry p b) (gate : count.toNat < AddRef.capacity) :
    inside b.record (refAddress b count+8) 8 := by
  rw [recordHigh]
  exact inside_offset g.record (d := AddRef.slotOffset count.toNat+8) (w := 8) (slotBound gate) (by decide)

theorem Geometry.slotAlign (g : Geometry p b) (gate : count.toNat < AddRef.capacity) :
    (refAddress b count).toNat % 8 = 0 ∧ (refAddress b count+8).toNat % 8 = 0 := by
  have n : (refAddress b count).toNat = b.packet.toNat + AddRef.slotOffset count.toNat :=
    offset_nat g.record (d := AddRef.slotOffset count.toNat) (w := 16) (slotBound gate) (by decide)
  have hi : (refAddress b count+8).toNat = b.packet.toNat + (AddRef.slotOffset count.toNat+8) := by
    rw [recordHigh]
    exact offset_nat g.record (d := AddRef.slotOffset count.toNat+8) (w := 8) (slotBound gate) (by decide)
  have := g.aligned b.packet (by simp)
  rw [n,hi]
  unfold AddRef.slotOffset AddRef.refsOffset AddRef.refSize
  omega

theorem Geometry.notWritten (g : Geometry p b) (gate : count.toNat < AddRef.capacity)
    (away : ¬ b.record.Contains v) :
    (∀ i < 8, v ≠ refAddress b count + BitVec.ofNat 64 i) ∧
    (∀ i < 8, v ≠ refAddress b count + 8 + BitVec.ofNat 64 i) ∧
    (∀ i < 8, v ≠ b.packet + 48 + BitVec.ofNat 64 i) :=
  ⟨fun _ hi eq => away (eq.symm ▸ offset_in g.record (g.slotLow gate) hi),
   fun _ hi eq => away (eq.symm ▸ offset_in g.record (g.slotHigh gate) hi),
   fun _ hi eq => away (eq.symm ▸ offset_in g.record g.usedRange hi)⟩

theorem Geometry.recordStack (g : Geometry p b) : b.record.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)

theorem Geometry.recordState (g : Geometry p b) : b.record.Disjoint b.state :=
  fun v pkt state => (List.pairwise_cons.mp g.apart).1 _ (by simp) v state pkt

theorem Geometry.kindArea (g : Geometry p b) : inside (b.stack p) (refKind p b) 8 :=
  g.localInside (off := refKindOffset p) (by cases p <;> decide) (by decide)

theorem Geometry.kindAlign (g : Geometry p b) : (refKind p b).toNat % 8 = 0 :=
  g.localAlign (off := refKindOffset p) (by cases p <;> decide) (by cases p <;> decide)

theorem Geometry.valueArea (g : Geometry p b) : inside (b.stack p) (refValue p b) 8 :=
  subinside (Geometry.scratchStack p b) (g.frameWord
    (off := bodyStart p + refValueOffset p) (by cases p <;> decide) (by decide))

theorem Geometry.valueAlign (g : Geometry p b) : (refValue p b).toNat % 8 = 0 := by
  have addr : (refValue p b).toNat = (b.fp p).toNat + (bodyStart p + refValueOffset p) :=
    offset_nat g.frameValid (d := bodyStart p + refValueOffset p) (w := 8)
      (by change _ ≤ frame p;cases p <;> decide) (by decide)
  have := g.fp_aligned
  rw [addr]
  have : (bodyStart p + refValueOffset p)%8 = 0 := by cases p <;> decide
  omega

theorem Geometry.recordInputs (g : Geometry p b) :
    b.record.Disjoint ⟨refKind p b,8⟩ ∧
    b.record.Disjoint ⟨refValue p b,8⟩ :=
  ⟨fun v hit here => g.recordStack v hit (submem g.kindArea here),
   fun v hit here => g.recordStack v hit (submem g.valueArea here)⟩

end Quic.AppFrames.Registered
