import Proofs.QuicOnClientHelloRemember

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.StreamDropRx (readLE_succ readLE_agree readLE_bound)
open Quic.StreamFree.Registered (wordAt written wordWritten)
open Quic.TPWrite.Registered (ByteWrite)

variable {p : Profile} {b : Buffers} {m u t : Bytes} {d : Nat} {cur last : Address}

theorem markPair (g : Geometry p b) (room : d + 16 ≤ frame p)
    (lo : u = written m (cell p b d) cur)
    (hi : t = written u (cell p b (d+8)) last) :
    Edit p b m t d (d+16) ∧ wordAt t (cell p b d) = cur ∧ wordAt t (cell p b (d+8)) = last := by
  have first := Edit.word (i := d) g (by omega) lo
  have second := Edit.word (i := d+8) g (by omega) hi
  refine ⟨first.thenEdit second (by omega) (by omega),?_,?_⟩
  · rw [second.atWord g (by omega) (by omega),lo,wordWritten]
  · rw [hi,wordWritten]

theorem tinyFlags (q : Offers) : (indicators q).toNat < 256 := by
  rw [← maskByte q,BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- The flag word starts with all high bytes clear. The byte-sized x86 OR
    instructions leave those seven bytes unchanged. -/
theorem writeFlagByte {q r : Offers} {v : Address} (fit : v.toNat + 8 ≤ 2^64)
    (old : wordAt m v = indicators q)
    (put : ByteWrite m t v (UInt8.ofBitVec ((indicators r).setWidth 8))) :
    wordAt t v = indicators r := by
  have small : readLE m v.toNat 8 < 256 := by
    have bound : readLE m v.toNat 8 < 2^64 := readLE_bound _ _ _
    have lt := tinyFlags q
    rw [← old,wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at lt
    exact lt
  have clear : readLE m (v.toNat+1) 7 = 0 := by
    rw [readLE_succ m _ 7] at small
    omega
  have high : readLE t (v.toNat+1) 7 = readLE m (v.toNat+1) 7 := by
    apply readLE_agree
    intro i hi
    let a : Address := BitVec.ofNat 64 (v.toNat+1+i)
    have pos : a.toNat = v.toNat+1+i := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have ne : a ≠ v := by intro eq;rw [eq] at pos;omega
    rw [← pos,put,if_neg ne]
  rw [wordAt,readLE_succ t _ 7,high,clear,Nat.mul_zero,Nat.add_zero,put,if_pos rfl]
  change BitVec.ofNat 64 ((indicators r).setWidth 8).toNat = _
  rw [BitVec.ofNat_toNat,lowFlags]

end Quic.OnClientHello.Registered
