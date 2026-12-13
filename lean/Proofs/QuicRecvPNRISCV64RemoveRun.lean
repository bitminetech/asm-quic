import Proofs.QuicRecvPNRISCV64LeafMemory
import Proofs.QuicRecvPNRISCV64LeafExit

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 400000

def removalTailEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : Nat → List Access
  | 0 => removeGuardEvents l ++ removeExitEvents l g
  | fuel + 1 => removeGuardEvents l ++ removeMoveEvents l g i ++ removalTailEvents l g (i + 1) fuel

def removalTailImage (space count i : Nat) : Nat → ByteMemory → ByteMemory
  | 0, mem => wordStore mem (space + countOffset) (count - 1)
  | fuel + 1, mem => removalTailImage space count (i + 1) fuel (copySlotImage mem space (i + 1) i)

theorem removalTailCongr {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {a b : ByteMemory} (same : BytesAgree a b) (count i fuel : Nat) (bound : i + fuel < 12) :
    BytesAgree (removalTailImage g.layout.space.base.toNat count i fuel a)
      (removalTailImage g.layout.space.base.toNat count i fuel b) := by
  induction fuel generalizing i a b with
  | zero => exact same.store _ _
  | succ fuel ih =>
    exact ih (same.copySlot _ _ _ (slotsBound loaded _ (by omega))) _ (by omega)

theorem removalTail {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (legal : (machineCount g).toNat ≤ 12) {i fuel : Nat}
    (sized : i + fuel + 1 = (machineCount g).toNat)
    {s : RAMMachine} (head : RemoveLoop l g 18 i s) :
    ∃ t, Fragment l g s (removalTailEvents l g i fuel) [] t ∧ PublishHead l g 126 t ∧
      BytesAgree (bytesAt g t) (removalTailImage g.layout.space.base.toNat (machineCount g).toNat i fuel (bytesAt g s)) := by
  induction fuel generalizing i s with
  | zero =>
    obtain ⟨a, guard, done, bytes⟩ := removeGuard loaded head legal (by omega)
    rw [if_neg (by omega : ¬ i + 1 < (machineCount g).toNat)] at done
    obtain ⟨t, exit, returned, memory⟩ := removeExit loaded done.loop (by omega)
    exact ⟨t, guard.append exit, returned, by simpa only [removalTailImage,bytes] using memory⟩
  | succ fuel ih =>
    obtain ⟨a, guard, move, bytes⟩ := removeGuard loaded head legal (by omega)
    rw [if_pos (by omega : i + 1 < (machineCount g).toNat)] at move
    obtain ⟨b, shifted, next, memory⟩ := removeMove loaded move (by omega)
    obtain ⟨t, tail, returned, final⟩ := ih (by omega) next
    rw [copyWordsImage loaded a _ _ (by omega) (by omega), bytes] at memory
    exact ⟨t, (guard.append shifted).append tail, returned,
      fun q valid => (final q valid).trans (removalTailCongr loaded memory _ _ _ (by omega) q valid)⟩

def removeRunEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  removeEntryEvents l g ++ removalTailEvents l g i ((machineCount g).toNat - i - 1) ++
    [event (addr l.actualEntry 126) 2]

theorem runRemove {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : RemoveEntry l g i s)
    (legal : (machineCount g).toNat ≤ 12) (active : i < (machineCount g).toNat) :
    ∃ t, Fragment l g s (removeRunEvents l g i) [] t ∧ PublishHead l g 166 t ∧
      BytesAgree (bytesAt g t)
        (removalTailImage g.layout.space.base.toNat (machineCount g).toNat i ((machineCount g).toNat - i - 1)
          (bytesAt g s)) := by
  obtain ⟨a, prefixRun, start, bytes⟩ := removeEntry loaded head legal active
  obtain ⟨b, tail, ret, memory⟩ := removalTail loaded legal
    (fuel := (machineCount g).toNat - i - 1) (by omega) start
  have jump := jumpAt (width := 2) loaded ret.site 40 (addr l.actualEntry 166)
    (immediateJump l.actualEntry 126 166 40 (by decide)) (siteAligned loaded .receiver 166 (by decide)) (by decide) rfl
  let t := afterJump b (addr l.actualEntry 126) (addr l.actualEntry 166) 2
  refine ⟨t, (prefixRun.append tail).append jump, ⟨afterJumpSite (dst := 166) (width := 2) ret.site,
    afterJumpKnown _ (by decide) (by decide) ret.stack,
    afterJumpKnown _ (by decide) (by decide) ret.seen,ret.saved⟩, ?_⟩
  simpa only [bytes] using memory

end Quic.RecvPN.RISCV64
