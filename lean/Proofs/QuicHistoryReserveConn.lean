import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveRing

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc
attribute [local irreducible] readLE

theorem connSpan (d : Data p) : Span d d.key.g.connection 2520 := by
  have h := d.l.admitted.2.2.2.1
  unfold Extent.Fits at h
  rw [d.l.connSize,← d.valid.size] at h
  exact ⟨h,d.l.alignment⟩

theorem sentField (d : Data p) :
    word d.a.readByte (d.key.g.connection+2192) = BitVec.ofNat 64 d.key.g.sent :=
  congrArg (BitVec.ofNat 64) d.l.sent

theorem capField (d : Data p) :
    word d.a.readByte (d.key.g.connection+2200) = BitVec.ofNat 64 d.key.g.cap :=
  congrArg (BitVec.ofNat 64) d.l.capacity

theorem ringHeadField (d : Data p) :
    word d.a.readByte (d.key.g.connection+2208) = BitVec.ofNat 64 d.key.g.head :=
  congrArg (BitVec.ofNat 64) d.l.ringHead

theorem countField (d : Data p) :
    word d.a.readByte (d.key.g.connection+2216) = BitVec.ofNat 64 d.key.g.ring.length :=
  congrArg (BitVec.ofNat 64) d.l.count

theorem addSlots (b : Address) (i n : Nat) :
    Offset b i + (BitVec.ofNat 64 n <<< (7 : Nat)) = Offset b (i+128*n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm 128 n]
  simp only [Offset,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc];rfl

theorem firstSlot (d : Data p) :
    Offset d.b.state d.key.g.sent + (BitVec.ofNat 64 d.key.g.head <<< (7 : Nat)) =
    Offset d.b.state (d.key.g.slot 0) := by
  have h : d.key.g.head % d.key.g.cap = d.key.g.head := by
    change d.l.head % d.l.cap = d.l.head
    rcases d.l.inside with lt|⟨z,_⟩
    · exact Nat.mod_eq_of_lt lt
    · simp [z]
  rw [addSlots,Geometry.slot,Nat.add_zero,h]

theorem trailerAddr (d : Data p) :
    Offset d.b.state d.key.g.sent + (BitVec.ofNat 64 d.key.g.cap <<< (7 : Nat)) =
    Offset d.b.state d.key.g.trailer := addSlots _ _ _

theorem trailerOld (d : Data p) :
    word d.a.readByte d.key.g.trailer = BitVec.ofNat 64 d.key.g.old :=
  congrArg (BitVec.ofNat 64) d.l.offset

theorem trailerCapacity (d : Data p) :
    word d.a.readByte (d.key.g.trailer+8) = BitVec.ofNat 64 d.key.g.capacity :=
  congrArg (BitVec.ofNat 64) d.l.room

theorem trailerLength (d : Data p) :
    word d.a.readByte (d.key.g.trailer+16) = BitVec.ofNat 64 d.key.g.times.length := by
  rw [timeLength]
  exact congrArg (BitVec.ofNat 64) d.l.length

theorem heapSpan (d : Data p) : Span d 952 8 := by
  have := (connSpan d).fit
  exact ⟨by omega,by decide⟩

theorem heapWord (d : Data p) :
    word d.a.readByte 952 = BitVec.ofNat 64 d.a.heap.bytes := by
  rw [d.l.resources.region]
  exact congrArg (BitVec.ofNat 64) d.l.resources.heap.size

theorem slotLimit {read : Address → BitVec 8} {m : Bytes} (h : EntryBytes d read m) :
    d.key.g.slots < 2^64 := by
  change d.a.requestSlots < _
  rw [← h.slots]
  exact StreamDropRx.readLE_bound _ _ 8

theorem pressureTest (d : Data p) (fit : d.key.g.slots < 2^64) :
    (BitVec.ofNat 64 d.key.g.slots).toNat ≤
      (BitVec.ofNat 64 d.key.g.capacity - BitVec.ofNat 64 d.key.g.times.length).toNat ↔
      ¬ pressure d.a := by
  have cap := capacityLimit d
  have le := (historySpace d.l).1
  change d.a.history.capacity ≤ 2^40 at cap
  rw [timeLength,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  change d.a.requestSlots < 2^64 at fit
  change d.a.requestSlots % 2^64 ≤ (2^64 - d.a.history.entries.length % 2^64 + d.a.history.capacity % 2^64) % 2^64 ↔ _
  unfold pressure
  omega

end Quic.HistoryReserve.Registered
