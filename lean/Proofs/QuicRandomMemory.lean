import Expected.QuicRandomMemory
import Proofs.QuicReseedMemory

namespace Quic.Random
open Quic.Baseline
export Quic.Reseed (plus)

variable {read written : Words} {key buf : Address} {m t : View}

theorem Packed.headers (h : Packed read written key buf) :
    written buf = 64 ∧ written (buf+8) = 24 ∧ written (buf+16) = 40 := by
  have size := h 0 (by decide)
  rw [show offset buf (8*0) = buf by simp [offset]] at size
  exact ⟨size,h 1 (by decide),h 2 (by decide)⟩

theorem Packed.payload (h : Packed read written key buf)
    (r : LittleEndian read m) (w : LittleEndian written t) :
    collect t (buf+24) 40 = collect m key 40 := by
  apply List.ext_getElem
  · simp [collect]
  intro i hi hj
  have bound : i < 40 := by simpa [collect] using hi
  have j := Nat.mod_lt i (by decide : 0 < 8)
  have b := w (offset buf (8 * (3 + i/8))) (i%8) j
  rw [h _ (by omega),plus,show 8*(3 + i/8) + i%8 = 24 + i by omega,packedWord,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),r _ _ j,plus,
    show 8*(3 + i/8-3) + i%8 = i by omega] at b
  simp only [collect,List.getElem_map,List.getElem_range]
  change UInt8.ofBitVec (t (offset (offset buf 24) i)) = _
  rw [plus,← b]

theorem collectSplit (m : View) (key : Address) (a b : Nat) :
    collect m key (a+b) = collect m key a ++ collect m (offset key a) b := by
  simp only [collect,List.range_add,List.map_append,List.map_map,Function.comp_def,plus]

theorem littleWord (key : Address) (r : LittleEndian read m) :
    collect m key 8 = little (read key) := by
  apply List.map_congr_left
  intro i hi
  rw [r _ _ (List.mem_range.mp hi)]

theorem Packed.digest (h : Packed read written key buf)
    (r : LittleEndian read m) (w : LittleEndian written t) :
    (EthLib.Cryptography.Hash.Sha256.hash32 (collect t (buf+24) 40).toByteArray).toList =
      block (collect m key 32) (read (key+32)) := by
  have split : collect m key 40 = collect m key 32 ++ collect m (key+32) 8 := collectSplit m key 32 8
  rw [h.payload r w,split,littleWord _ r];rfl

#print axioms Packed.digest
end Quic.Random
