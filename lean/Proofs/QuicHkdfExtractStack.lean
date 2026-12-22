import Expected.QuicHkdfExtractStack
import Proofs.AsmCrypto.Baseline

namespace Quic.HkdfExtract

open Crypto.Baseline (Region)
variable {low : Addr} {n i j k : Nat}

def slice (low : Addr) (off size : Nat) : Region := ⟨atByte low off,size⟩

theorem Stack.index (h : Stack low n) (hi : i < n) :
    (atByte low i).toNat = low.toNat + i := by
  have := h.fits
  rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Stack.valid (h : Stack low n) (hi : i < n) (bound : i+j ≤ n) :
    (slice low i j).Valid := by
  change (atByte low i).toNat + j ≤ 2^64
  rw [h.index hi]
  have := h.fits
  omega

theorem Stack.mem (h : Stack low n) (hi : i < n) (p : Addr) :
    (slice low i j).Contains p ↔ low.toNat+i ≤ p.toNat ∧ p.toNat < low.toNat+i+j := by
  simp only [Region.Contains, slice, h.index hi]

theorem Stack.sub (h : Stack low n) (hi : i < n) (bound : i+j ≤ k)
    (p : Addr) (inSlice : (slice low i j).Contains p) : within low k p := by
  rw [h.mem hi] at inSlice
  unfold within
  omega

theorem Stack.disjoint {l : Nat} (h : Stack low n) (hi : i < n) (hk : k < n)
    (apart : i+j ≤ k ∨ k+l ≤ i) : (slice low i j).Disjoint (slice low k l) := by
  intro p
  rw [h.mem hi,h.mem hk]
  omega

theorem Stack.absolute (h : Stack low n) (hi : i < n) : within low n (atByte low i) := by
  rw [within,h.index hi]
  omega

theorem Stack.mod8 (h : Stack low n) (hi : i < n) (align : i%8 = 0) :
    (atByte low i).toNat%8 = 0 := by
  rw [h.index hi]
  have := h.aligned
  omega

theorem Stack.mod16 (h : Stack low n) (hi : i < n) :
    (atByte low i).toNat%16 = i%16 := by
  rw [h.index hi, Nat.add_mod, h.aligned, Nat.zero_add, Nat.mod_mod]

end Quic.HkdfExtract
