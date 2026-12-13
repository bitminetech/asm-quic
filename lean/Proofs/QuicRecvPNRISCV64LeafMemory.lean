import Proofs.QuicRecvPNRISCV64RemoveIteration

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 350000

def BytesAgree (a b : ByteMemory) : Prop := ∀ q < 2^64, a q = b q

theorem BytesAgree.word {a b : ByteMemory} (same : BytesAgree a b) (p : Nat)
    (fits : p + 8 ≤ 2^64) : readWord a p = readWord b p := by
  unfold readWord
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have lane := List.mem_range.mp hi
  rw [same (p + i) (by omega)]

theorem BytesAgree.store {a b : ByteMemory} (same : BytesAgree a b) (p value : Nat) :
    BytesAgree (wordStore a p value) (wordStore b p value) := by
  intro q valid
  unfold wordStore
  split
  · rfl
  · exact same q valid

def copySlotImage (mem : ByteMemory) (space src dst : Nat) : ByteMemory :=
  let sourceAddress := slotAddress space src
  let to := slotAddress space dst
  wordStore (wordStore mem to (readWord mem sourceAddress)) (to + 8) (readWord mem (sourceAddress + 8))

theorem BytesAgree.copySlot {a b : ByteMemory} (same : BytesAgree a b) (space src dst : Nat)
    (fits : slotAddress space src + 16 ≤ 2^64) :
    BytesAgree (copySlotImage a space src dst) (copySlotImage b space src dst) := by
  dsimp only [copySlotImage]
  rw [same.word _ (by omega), same.word _ (by omega)]
  exact (same.store _ _).store _ _

theorem slotsBound {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (i : Nat) (bound : i < 12) :
    slotAddress g.layout.space.base.toNat i + 16 ≤ 2^64 := by
  have size := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at size
  unfold slotAddress rangesOffset
  omega

theorem copyWordsImage {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) (src dst : Nat) (srcBound : src < 12) (dstBound : dst < 12) :
    copyWords g s (slot g src) (slot g dst) =
      copySlotImage (bytesAt g s) g.layout.space.base.toNat src dst := by
  have wrapSrc := slotNoWrap loaded src 0 srcBound (Or.inl rfl)
  simp only [addr, BitVec.add_zero] at wrapSrc
  unfold copyWords copySlotImage
  rw [wordReadBytes g s _ wrapSrc,
    wordReadBytes g s _ (slotNoWrap loaded src 8 srcBound (Or.inr rfl)),
    slotsZero loaded src srcBound, slotsZero loaded dst dstBound,
    slotsAddress loaded src 8 srcBound (by decide), slotsAddress loaded dst 8 dstBound (by decide)]

end Quic.RecvPN.RISCV64
