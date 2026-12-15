import Proofs.QuicDropSpaceRecordsScan
import Proofs.QuicDropSpaceRecordsARM64Test

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}


open Quic.RingTidy.ARM64 (ExecutionEntry metadata records word slotInfoAddress slotLive scanTrace)

structure Last (c : Call os) (s : State) : Prop where
  live : Live c (complete c.a.data c.a.q c.a.r) s
  positive : 0 < c.a.r.count
  start : s.pc = c.a.b.base-80
  metaPtr : metadata s = conn c.a.b c.a.q+2200
  data : records s = offset c.a.b.state c.a.r.records
  link : reg s 30 = addr c.a.b.base 55

private theorem plusZero (p : Word) : p + 0 = p := by simp

theorem Last.values (h : Last c s) : word s 0 = w c.a.r.capacity ∧
    word s 8 = w c.a.r.head ∧ word s 16 = w c.a.r.count := by
  have header := h.live.mem.geometry ((completeRing c.valid.layout c.a.data).trans c.valid.ring)
  have a (p : Word) : p+2200+8 = p+2208 := by simp [BitVec.add_assoc]
  have b (p : Word) : p+2200+16 = p+2216 := by simp [BitVec.add_assoc]
  unfold word
  rw [h.metaPtr,plusZero,a,b]
  exact ⟨header.capacity,header.head,header.count⟩

theorem Last.dimensions (h : Last c s) : (word s 0).toNat = c.a.r.capacity ∧
    (word s 8).toNat = c.a.r.head ∧ (word s 16).toNat = c.a.r.count := by
  obtain ⟨a,b,d⟩ := h.values
  rw [a,b,d]
  exact ⟨wn c.valid.small.2.1,wn c.valid.small.1,wn c.valid.small.2.2⟩

theorem Last.address (h : Last c s) : slotInfoAddress s = slotAddress c.a.b c.a.r := by
  funext j
  rw [slotInfoAddress,h.data]
  rfl

theorem Last.surviving (h : Last c s) :
    Remaining c.a.r (complete c.a.data c.a.q c.a.r) (slotLive s) := by
  intro i hi
  have valid := slotBound c.a.r i hi c.valid.layout.ringOccupied
  rw [slotLive,h.address]
  exact c.valid.readLive h.live.mem.state valid

theorem Last.entry (h : Last c s) : ExecutionEntry (c.a.b.base-80) s := by
  have permits := h.live.mem.permits
  obtain ⟨cap,hd,num⟩ := h.dimensions
  have a : metadata s + 8 = conn c.a.b c.a.q+2208 := by rw [h.metaPtr];simp [BitVec.add_assoc]
  have b : metadata s + 16 = conn c.a.b c.a.q+2216 := by rw [h.metaPtr];simp [BitVec.add_assoc]
  have fitH : Fits c.a.b.ram (metadata s+8) 8 := by
    rw [a];exact c.fitsConn (j := 2208) (by decide)
  have fitN : Fits c.a.b.ram (metadata s+16) 8 := by
    rw [b];exact c.fitsConn (j := 2216) (by decide)
  refine ⟨h.start,h.live.running,permits.tidy,?_,?_,?_,?_,?_,?_,permits.stateWrite _ fitH,
    permits.stateWrite _ fitN,?_,?_⟩
  · rw [h.live.sp];exact c.alignedFP
  · intro off mem
    apply permits.stateRead
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · rw [plusZero,h.metaPtr];exact c.fitsConn (j := 2200) (by decide)
    · exact fitH
    · exact fitN
  · intro j hj
    rw [cap] at hj
    rw [h.address,slotAddress]
    change s.mem.canRead (offset c.a.b.state c.a.r.records + (w j <<< (7 : Nat)) + 16) 8 = true
    rw [slotAddr]
    exact permits.stateRead _ (c.fitsRAM (c.valid.slot hj))
  · rw [cap];exact c.valid.layout.capacityBound
  · rw [hd,cap];exact c.valid.layout.headLt h.positive
  · rw [num,cap];exact c.valid.layout.ringOccupied
  · have apart := c.textApart (.inl fitH) (tidyText c.a.b) (by simp [Text])
    exact fun i hi j hj => (apart j hj i hi).symm
  · have apart := c.textApart (.inl fitN) (tidyText c.a.b) (by simp [Text])
    exact fun i hi j hj => (apart j hj i hi).symm

theorem limitedScan (base : Word) (atSlot : Nat → Word) {f g : Nat → Bool} (r : Ring)
    (head : r.head < r.capacity) (agree : ∀ j < r.count, f (r.slot j) = g (r.slot j)) :
    scanTrace base atSlot f r.capacity r.head r.count =
    scanTrace base atSlot g r.capacity r.head r.count := by
  have go (n i : Nat) (hi : i+n ≤ r.count) :
      scanTrace base atSlot f r.capacity (r.slot i) n =
      scanTrace base atSlot g r.capacity (r.slot i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [scanTrace,scanTrace,agree i (by omega),nextSlot r (by omega),ih (i+1) (by omega)]
  simpa only [firstSlot r head] using go r.count 0 (by omega)

theorem Last.trace (h : Last c s) :
    Quic.RingTidy.ARM64.publicTrace (c.a.b.base-80) s = tidyTrace c.a.key := by
  obtain ⟨cap,hd,num⟩ := h.dimensions
  have agree (i : Nat) (hi : i < c.a.r.count) : slotLive s (c.a.r.slot i) = active c.a.key (c.a.r.slot i) :=
    (h.surviving i hi).trans (activeSlot c.valid hi).symm
  rw [Quic.RingTidy.ARM64.publicTrace,Quic.RingTidy.ARM64.finishTrace,h.metaPtr,cap,hd,num,h.address,
    limitedScan _ _ _ (c.valid.layout.headLt h.positive) agree]
  rfl

end Quic.DropSpaceRecords.ARM64
