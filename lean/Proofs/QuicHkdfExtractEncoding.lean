import Expected.QuicHkdfExtractMemory
import Proofs.QuicHkdfExtractReference
import Proofs.QuicHkdfExtractStack
import Proofs.AsmCrypto.HMACSHA256.EncodedByteList

namespace Quic.HkdfExtract

open Crypto.HMACSHA256 (EncodedByteList)
variable {m t : Reader} {low a b p : Addr} {i j k n : Nat}

theorem plus (a : Addr) (i j : Nat) : atByte (atByte a i) j = atByte a (i+j) := by
  rw [atByte,atByte,atByte,BitVec.ofNat_add,BitVec.add_assoc]

theorem input_valid (m : Reader) (a : Addr) : valid (input m a) := by
  unfold input
  split
  · exact valid_none
  · rw [valid_present,List.length_map,List.length_range]

theorem input_byte (m : Reader) (a : Addr) (hi : i < 32) :
    (block (input m a)).bytes[i]!.toBitVec =
      if a = 0 then 0 else m (atByte a i) := by
  have fit : i < (block (input m a)).bytes.size := by rw [count (input_valid m a)];exact hi
  rw [getElem!_pos (block (input m a)).bytes i fit,ByteArray.getElem_eq_getElem_data]
  unfold input
  split <;> simp_all only [block,bytes,Option.getD,
    List.getElem_toArray,List.getElem_replicate,List.getElem_map,List.getElem_range]
  all_goals rfl

theorem inside (fit : a.toNat + n ≤ 2^64) (hi : i < n) : within a n (atByte a i) := by
  rw [within,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Source.away (h : Source low n a) (ne : a ≠ 0) (hi : i < 32) :
    ¬ within low n (atByte a i) :=
  (h ne).2 _ (inside (h ne).1 hi)

structure Header (rd : WordReader) (a : Addr) : Prop where
  size : rd a = 56
  off : rd (a+8) = 24
  len : rd (a+16) = 32

def Filled (before after : Reader) (src dst : Addr) : Prop :=
  ∀ i < 32, after (atByte dst i) = if src = 0 then 0 else before (atByte src i)

theorem Filled.zero (null : a = 0) (h : ∀ i < 32, t (atByte b i) = 0) :
    Filled m t a b := by simpa [Filled,null] using h

theorem Filled.copy (ne : a ≠ 0) (h : ∀ i < 32, t (atByte b i) = m (atByte a i)) :
    Filled m t a b := by
  intro i hi
  rw [if_neg ne];exact h i hi

theorem Filled.keep {u : Reader} (h : Filled m t a b)
    (keep : ∀ i < 32, u (atByte b i) = t (atByte b i)) : Filled m u a b :=
  fun i hi => (keep i hi).trans (h i hi)

theorem Header.keep {rd wr : WordReader} (h : Header rd b)
    (keep : ∀ i < 3, wr (atByte b (8*i)) = rd (atByte b (8*i))) : Header wr b := by
  have size : wr b = rd b := by simpa [atByte] using keep 0 (by decide)
  exact ⟨size.trans h.size,(keep 1 (by decide)).trans h.off,(keep 2 (by decide)).trans h.len⟩

theorem encoded {mem : Arm64.Memory} (h : Header mem.read64 b)
    (data : Filled m mem.read8 a (atByte b 24)) :
    EncodedByteList mem b (block (input m a)) := by
  refine ⟨h.size,h.off,?_,?_⟩
  · rw [count (input_valid m a)]
    exact h.len
  · intro i
    have hi := Nat.lt_of_lt_of_eq i.isLt (count (input_valid m a))
    change mem.read8 (atByte b (24+i.val)) = _
    rw [← plus,data i.val hi,input_byte m a hi]

end Quic.HkdfExtract
