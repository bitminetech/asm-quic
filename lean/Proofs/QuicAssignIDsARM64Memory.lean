import Proofs.QuicAssignIDsARM64Commit
import Proofs.QuicAssignIDsWords

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline
open Quic.StreamCredit.ARM64 (read8_write64_other read64_write64_other read64_write64
  perm_write64 writable_write64 readable_write64)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def slotFlags (input : Input) : List Flag := input.newestFirst.map fun s => (s.slot, s.id.isNone)

theorem initialFlagImage {b : Layout} {m : Memory} (xs : List Stream)
    (agrees : listImage b m.read64 xs) :
    FlagImage b m (xs.map fun s => (s.slot, s.id.isNone)) := by
  induction xs with
  | nil => trivial
  | cons row rest ih =>
    rcases agrees with ⟨wid, wnext, tail⟩
    refine ⟨?_, ?_, ih tail⟩
    · rw [wid]
      cases hid : row.id with
      | none => simp [initialID, hid]
      | some id =>
        have bound := id.isLt
        have diff : BitVec.ofNat 64 id.val ≠ noID := by
          intro eq
          have hn := congrArg BitVec.toNat eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show id.val < 2^64 by omega)] at hn
          change id.val = 18446744073709551615 at hn
          omega
        simp [initialID, hid, diff]
    · rw [wnext]
      cases rest <;> rfl

theorem clear_only_bits (slot : Nat) (xs : List Flag) :
    linkWord (clear slot xs).head? = linkWord xs.head? := by
  cases xs <;> rfl

def applyPair (b : Layout) (m : Memory) (slot : Nat) (value : Word) (count : Nat) : Memory :=
  (m.write64 (b.idWord slot) value).write64 b.openedWord (BitVec.ofNat 64 count)

theorem readPairConn {b : Layout} {input : Input} (wf : WellFormed b input) (m : Memory)
    {slot off : Nat} (hs : slot < b.streamCount) (hi : off + 8 ≤ connectionSize)
    (apart : off + 8 ≤ openedOffset ∨ openedOffset + 8 ≤ off) (value : Word) (count : Nat) :
    (applyPair b m slot value count).read64 (address b.conn off) =
      m.read64 (address b.conn off) := by
  unfold applyPair
  rw [read64_write64_other _ b.openedWord (address b.conn off) _
    (fun _ i _ j => connWordApart wf hi (by decide) apart i j),
    read64_write64_other _ (b.idWord slot) (address b.conn off) _
      (fun _ i _ j => connStreamApart wf hs hi (by decide) i j)]

theorem readPairStreamOther {b : Layout} {input : Input} (wf : WellFormed b input) (m : Memory)
    {slot other off : Nat} (hs : slot < b.streamCount) (ho : other < b.streamCount)
    (hi : off + 8 ≤ streamSize)
    (apart : other ≠ slot ∨ off + 8 ≤ idOffset ∨ idOffset + 8 ≤ off) (value : Word) (count : Nat) :
    (applyPair b m slot value count).read64 (address (b.stream other) off) =
      m.read64 (address (b.stream other) off) := by
  unfold applyPair
  rw [read64_write64_other _ b.openedWord (address (b.stream other) off) _
    (fun _ i _ j => (connStreamApart wf ho (by decide : openedOffset + 8 ≤ connectionSize) hi j i).symm),
    read64_write64_other _ (b.idWord slot) (address (b.stream other) off) _
      (fun _ i _ j => streamsApart wf ho hs hi (by decide) apart i j)]

theorem readPairID {b : Layout} {input : Input} (wf : WellFormed b input) (m : Memory)
    {slot : Nat} (hs : slot < b.streamCount) (value : Word) (count : Nat) :
    (applyPair b m slot value count).read64 (b.idWord slot) = value := by
  unfold applyPair
  rw [read64_write64_other _ b.openedWord (b.idWord slot) _ (fun _ i _ j =>
      (connStreamApart wf hs (by decide : openedOffset + 8 ≤ connectionSize)
        (by decide : idOffset + 8 ≤ streamSize) j i).symm), read64_write64]

theorem clearImage {b : Layout} {input : Input} (wf : WellFormed b input) (m : Memory)
    (links : List Flag) {slot : Nat} (hs : slot < b.streamCount)
    (inTable : ∀ row ∈ links, row.1 < b.streamCount)
    {value : Word} (valid : value ≠ noID) (count : Nat) (image : FlagImage b m links) :
    FlagImage b (applyPair b m slot value count) (clear slot links) := by
  induction links with
  | nil => trivial
  | cons row rest ih =>
    have hr := inTable row List.mem_cons_self
    rcases image with ⟨rid, rn, restImage⟩
    refine ⟨?_, ?_, ih (fun x member => inTable x (List.mem_cons_of_mem row member)) restImage⟩
    · change ((applyPair b m slot value count).read64 (b.idWord row.1) = noID) ↔
        (row.2 && row.1 != slot) = true
      by_cases eq : row.1 = slot
      · rw [eq, readPairID wf m hs]
        simp [valid]
      · have same : (applyPair b m slot value count).read64 (b.idWord row.1) =
              m.read64 (b.idWord row.1) :=
            readPairStreamOther wf m hs hr (by decide : idOffset + 8 ≤ streamSize) (.inl eq) value count
        rw [same, rid]
        simp [eq]
    · change (applyPair b m slot value count).read64 (address (b.stream row.1) nextOffset) =
        linkWord (clear slot rest).head?
      rw [readPairStreamOther wf m hs hr (by decide : nextOffset + 8 ≤ streamSize)
        (.inr (.inl (by decide))), rn, clear_only_bits]

theorem bytePair {b : Layout} {input : Input} (wf : WellFormed b input) (m : Memory)
    {slot : Nat} (hs : slot < b.streamCount) {a value : Word} (count : Nat)
    (outsideID : ¬ (Region.mk (b.idWord slot) 8).Contains a)
    (outsideCount : ¬ (Region.mk b.openedWord 8).Contains a) :
    (applyPair b m slot value count).read8 a = m.read8 a := by
  have one : Fits b.stateRegion (b.idWord slot) 8 := fitsStream wf hs (by decide)
  have two : Fits b.stateRegion b.openedWord 8 := fitsConn wf (by decide)
  have inside {q : Address} (fit : Fits b.stateRegion q 8) {i : Nat} (hi : i < 8) :
      (Region.mk q 8).Contains (address q i) := by
    apply containsByte (show Fits ⟨q, 8⟩ q 8 from ⟨Nat.le_refl _, Nat.le_refl _⟩) _ hi
    change q.toNat + 8 ≤ 2^64
    have hBound : b.state.toNat + b.extent ≤ 2^64 := wf.bValid
    exact Nat.le_trans fit.2 hBound
  unfold applyPair
  rw [read8_write64_other _ b.openedWord a _ (fun _ hi eq => outsideCount (eq.symm ▸ inside two hi)),
    read8_write64_other _ (b.idWord slot) a _ (fun _ hi eq => outsideID (eq.symm ▸ inside one hi))]

end Quic.AssignIDs.ARM64
