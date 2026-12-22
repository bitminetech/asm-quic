import Expected.QuicReseedMemory

namespace Quic.Reseed
open Quic.Baseline

variable {read written : Words} {key entropy block : Address} {m t : View}

theorem plus (a : Address) (i j : Nat) : offset (offset a i) j = offset a (i+j) := by
  simp only [offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem Packed.headers (h : Packed read written key entropy block) :
    written block = 88 ∧ written (block+8) = 24 ∧ written (block+16) = 64 := by
  have size := h 0 (by decide)
  rw [show offset block (8*0) = block by simp [offset]] at size
  exact ⟨size,h 1 (by decide),h 2 (by decide)⟩

theorem Packed.byte (h : Packed read written key entropy block)
    (r : LittleEndian read m) (w : LittleEndian written t) (i : Nat) (hi : i < 64) :
    t (offset (block+24) i) =
      if i < 32 then m (offset key i) else m (offset entropy (i-32)) := by
  have j := Nat.mod_lt i (by decide : 0 < 8)
  have b := w (offset block (8 * (3 + i/8))) (i%8) j
  rw [h _ (by omega),plus,show 8 * (3 + i/8) + i%8 = 24 + i by omega] at b
  change t (offset (offset block 24) i) = _
  rw [plus,← b,packedWord,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  split
  · rw [if_pos (by omega),r _ _ j,plus,show 8*(3 + i/8-3) + i%8 = i by omega]
  · rw [if_neg (by omega),r _ _ j,plus,show 8*(3 + i/8-7) + i%8 = i-32 by omega]

theorem Packed.payload (h : Packed read written key entropy block)
    (r : LittleEndian read m) (w : LittleEndian written t) :
    collect t (block+24) 64 = collect m key 32 ++ collect m entropy 32 := by
  apply List.ext_getElem
  · simp [collect]
  intro i hi hj
  have hi' : i < 64 := by simpa [collect] using hi
  by_cases lo : i < 32
  · rw [List.getElem_append_left (by simpa [collect])]
    simp [collect]
    exact (h.byte r w i hi').trans (by rw [if_pos lo])
  · rw [List.getElem_append_right (by simp [collect];omega)]
    simp [collect]
    exact (h.byte r w i hi').trans (by rw [if_neg lo])

end Quic.Reseed
