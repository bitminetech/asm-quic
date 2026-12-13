import Proofs.QuicRecvPNRISCV64InsertMove
import Proofs.QuicRecvPNRISCV64InsertExit

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 500000

def insertionTailEvents (l : Load .linuxRV) (g : Guest) (i k : Nat) : Nat → List Access
  | 0 => [event (addr (Linked.insertEntry l) 32) 4] ++ insertExitEvents l g i
  | fuel + 1 => [event (addr (Linked.insertEntry l) 32) 4] ++
    insertMoveEvents l g k ++ insertionTailEvents l g i (k - 1) fuel

def insertionTailImage (space i count packet k : Nat) : Nat → ByteMemory → ByteMemory
  | 0, mem => insertionWrite space i count packet mem
  | fuel + 1, mem => insertionTailImage space i count packet (k - 1) fuel
    (copySlotImage mem space (k - 1) k)

theorem insertionTailCongr {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {a b : ByteMemory} (same : BytesAgree a b) (i count packet k fuel : Nat) (bound : k < 12) :
    BytesAgree (insertionTailImage g.layout.space.base.toNat i count packet k fuel a)
      (insertionTailImage g.layout.space.base.toNat i count packet k fuel b) := by
  induction fuel generalizing k a b with
  | zero => exact ((same.store _ _).store _ _).store _ _
  | succ fuel ih =>
    exact ih (same.copySlot _ _ _ (slotsBound loaded _ (by omega))) _ (by omega)

theorem insertionTail {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i k fuel : Nat} (sized : i + fuel = k) (bound : k < 12)
    {s : RAMMachine} (head : InsertLoop l g 32 i k s) :
    ∃ t, Fragment l g s (insertionTailEvents l g i k fuel) [] t ∧ PublishHead l g 166 t ∧
      BytesAgree (bytesAt g t) (insertionTailImage g.layout.space.base.toNat i (insertCursor g + 1)
        (machinePacket g).toNat k fuel (bytesAt g s)) := by
  induction fuel generalizing k s with
  | zero =>
    have kEq : k = i := by omega
    subst k
    obtain ⟨a, guard, done, bytes⟩ := insertGuard loaded head bound (by omega)
    have oui : i ≤ i := Nat.le_refl _
    simp only [Nat.add_zero, if_pos oui] at done
    obtain ⟨t, exit, returned, memory⟩ := insertExit loaded done bound
    exact ⟨t, guard.append exit, returned, by simpa only [insertionTailImage,bytes] using memory⟩
  | succ fuel ih =>
    obtain ⟨a, guard, move, bytes⟩ := insertGuard loaded head bound (by omega)
    rw [if_neg (by omega : ¬ k ≤ i)] at move
    obtain ⟨b, shifted, next, memory⟩ := insertMove loaded move bound (by omega)
    obtain ⟨t, tail, returned, final⟩ := ih (by omega) (by omega) next
    rw [copyWordsImage loaded a _ _ (by omega) bound, bytes] at memory
    exact ⟨t, (guard.append shifted).append tail, returned,
      fun q valid => (final q valid).trans (insertionTailCongr loaded memory _ _ _ _ _ (by omega) q valid)⟩

def insertRunEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  insertEntryEvents l g ++ insertRouteEvents l i ++
    if i = 12 then [] else
      insertCapacityEvents l g ++ insertSeedEvents l g ++
        insertionTailEvents l g i (insertCursor g) (insertCursor g - i)

def insertRunImage (g : Guest) (i : Nat) (mem : ByteMemory) : ByteMemory :=
  if i = 12 then mem else insertionTailImage g.layout.space.base.toNat i (insertCursor g + 1)
    (machinePacket g).toNat (insertCursor g) (insertCursor g - i) mem

theorem runInsert {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : InsertEntry l g i s)
    (legal : (machineCount g).toNat ≤ 12) (active : i ≤ (machineCount g).toNat) :
    ∃ t, Fragment l g s (insertRunEvents l g i) [] t ∧ PublishHead l g 166 t ∧
      BytesAgree (bytesAt g t) (insertRunImage g i (bytesAt g s)) := by
  obtain ⟨a, prefixRun, guard, bytes0⟩ := insertEntry loaded head legal active
  obtain ⟨b, route, routed, selected⟩ := insertRoute loaded guard (by omega)
  by_cases full : i = 12
  · rw [if_pos full] at selected
    simp only [insertRunEvents, insertRunImage, if_pos full, List.append_nil]
    exact ⟨b, prefixRun.append route, selected, fun q _ => congrFun (routed.trans bytes0) q⟩
  · rw [if_neg full] at selected
    obtain ⟨c, capacity, seed, bytes1⟩ := insertCapacity loaded selected legal
    obtain ⟨d, prep, ready, bytes2⟩ := insertSeed loaded seed
    have ordered : i ≤ insertCursor g := by unfold insertCursor; omega
    have bound : insertCursor g < 12 := by unfold insertCursor; omega
    obtain ⟨t, tail, returned, memory⟩ := insertionTail loaded
      (fuel := insertCursor g - i) (by omega) bound ready
    simp only [insertRunEvents, insertRunImage, if_neg full]
    refine ⟨t, (prefixRun.append route).append ((capacity.append prep).append tail), returned, ?_⟩
    rw [bytes2, bytes1, routed, bytes0] at memory
    exact memory

end Quic.RecvPN.RISCV64
