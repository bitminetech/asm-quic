import Proofs.QuicFrameNewCidEdits

namespace Quic.FrameNewCid.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (written)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {m : Bytes} {p : Profile}

def moveWord (b : Buffers) (m : Bytes) (i : Nat) :=
  saveWord b m (104+i) (slotWord b m (160+i))

def promote (b : Buffers) (m : Bytes) :=
  [0,8,16,24,32,40,48].foldl (moveWord b) m

def marked (b : Buffers) (m : Bytes) :=
  saveWord b m 72 (slotWord b m 72 ||| 65536)

def cleared (b : Buffers) (m : Bytes) :=
  saveWord b m 192 absent

theorem slot_after (g : Geometry p b) (d v x : Nat)
    (ok : d + 8 ≤ 2520) (apart : d + 8 ≤ x ∨ x + 8 ≤ d) :
    slotWord b (saveWord b m d v) x = slotWord b m x := by
  unfold slotWord
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  simp only [view,saveWord,written,Write.apply,g.slot_address d ok]
  rw [if_neg (by omega)]

theorem source_after (g : Geometry p b) (m : Bytes) (i j : Nat) (h : i ≤ 48) :
    slotWord b (moveWord b m i) (160+j) = slotWord b m (160+j) :=
  slot_after g _ _ _ (by omega) (.inl (by omega))

theorem move_pair (g : Geometry p b) (m : Bytes) (i : Nat) (hi : i ≤ 40) :
    moveWord b (moveWord b m i) (i+8) =
      saveWord b (moveWord b m i) (104+(i+8)) (slotWord b m (160+(i+8))) := by
  unfold moveWord
  rw [slot_after g _ _ _ (by omega) (.inl (by omega))]

end Quic.FrameNewCid.Registered
