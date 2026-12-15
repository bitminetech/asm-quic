import Proofs.QuicDropSpaceRecordsBits

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)

theorem slotAddr (state : Address) (r : Ring) (i : Nat) :
    offset state r.records + (w i <<< (7 : Nat)) + 16 =
    offset state (r.records + 128*i + 16) := by
  have shift : w i <<< (7 : Nat) = w (128*i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [w,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    omega
  rw [shift,Registered.add]
  exact Registered.add _ _ 16

theorem nextSlot (r : Ring) (cap : r.capacity > 0) (i : Nat) :
    RingTidy.advanceHead r.capacity (r.slot i) = r.slot (i+1) := by
  have small : r.slot i < r.capacity := Nat.mod_lt _ cap
  have eq : r.slot (i+1) = (r.slot i + 1) % r.capacity := by
    unfold Ring.slot RingTidy.slot
    rw [Nat.mod_add_mod,Nat.add_assoc]
  rw [eq,RingTidy.advanceHead]
  split
  · rename_i wrap
    rw [wrap,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem firstSlot (r : Ring) (head : r.head < r.capacity) : r.slot 0 = r.head :=
  Nat.mod_eq_of_lt head

variable {p : Profile} {a : Input} {l : Layout a.q a.r} {loan : Loan}

theorem Valid.readLive (v : Valid p a l loan) {f : RingTidy.MachineBytes} {d : Bytes}
    (h : Mirrors f a.b.ram d) {j : Nat} (hj : j < a.r.capacity) :
    (RingTidy.machineWord f (offset a.b.state a.r.records + (w j <<< (7 : Nat)) + 16)).getLsbD 24 =
    survivors d a.r j := by
  rw [slotAddr]
  let i := a.r.records + 128*j + 16
  have word : RingTidy.machineWord f (offset a.b.state i) = w (readWord d i) :=
    h.read v.ext (v.slot hj)
  rw [word]
  change _ = (d (i+3)).toNat.testBit 0
  rw [wordBit,← liveMask]
  exact (RingTidy.mask_bit _ 24 (by decide)).symm

def Remaining (r : Ring) (d : Bytes) (f : Nat → Bool) :=
  ∀ i < r.count, f (r.slot i) = survivors d r (r.slot i)

theorem tidyFrom {d : Bytes} {r : Ring} {f : Nat → Bool} (q : Request)
    (h : Remaining r d f) (pos : 0 < r.count) :
    tidy d q r = writeWord (writeWord d (q.connection+2208)
      (RingTidy.nextHead f r.capacity r.head r.count)) (q.connection+2216)
      (RingTidy.nextCount f r.capacity r.head r.count) := by
  have eq : RingTidy.removed (survivors d r) r.capacity r.head r.count =
      RingTidy.removed f r.capacity r.head r.count := by
    apply tidyEqual
    intro j _ hj
    exact (h j (by omega)).symm
  unfold tidy
  rw [if_neg (by omega : r.count ≠ 0)]
  simp only [RingTidy.nextHead,RingTidy.nextCount,← eq]
  rfl

theorem Valid.nextBounds (v : Valid p a l loan) (pos : 0 < a.r.count) (f : Nat → Bool) :
    RingTidy.nextHead f a.r.capacity a.r.head a.r.count < 2^64 ∧
    RingTidy.nextCount f a.r.capacity a.r.head a.r.count < 2^64 := by
  have cap := v.layout.ringOccupied
  obtain ⟨_,bound,count⟩ := v.small
  exact ⟨Nat.lt_trans (Nat.mod_lt _ (show a.r.capacity > 0 by omega)) bound,
    by unfold RingTidy.nextCount;omega⟩

end Registered

end Quic.DropSpaceRecords
