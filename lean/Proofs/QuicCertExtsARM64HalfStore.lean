import Proofs.QuicCertExtsARM64After

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Address)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, Quic.StreamAdvance.ARM64.perm_write8, ih]

private theorem lazy_write8 (m : Memory) (a q : Address) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 a v).isLazyFree q = false := by
  by_cases eq : q = a
  · subst q
    unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem nonLazy_write8 (m : Memory) (a q : Address) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 a v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at ⊢ h
      exact ⟨lazy_write8 m a q v h.1, ih _ h.2⟩

private theorem readable_write8 (m : Memory) (a q : Address) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at ⊢ h
  exact ⟨h.1, nonLazy_write8 _ _ _ _ _ h.2⟩



theorem frameByte {allowed : Address → Prop} (m : Memory) (v : Address) (b : BitVec 8)
    (ok : allowed v) : MemoryFrame allowed m (m.write8 v b) := by
  refine ⟨?_,fun q => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,fun q n => readable_write8 _ _ _ _ _⟩
  intro q out
  have ne : q ≠ v := by intro h; exact out (h.symm ▸ ok)
  simp [Memory.read8,Memory.write8,ne]

theorem putHalf (e : Loaded load a) {v : Address} {i k : Nat}
    (cell : RowCell os.profile a.b v i) (small : k < 2^16) (f : Framed a s)
    (store : t.mem = s.mem.write16 v ((BitVec.ofNat 64 k).setWidth 16)) :
    Framed a t ∧ bytes t.mem = (Write.mk i 2 k).apply (bytes s.mem) := by
  have fit : v.toNat+2 ≤ 2^64 := subvalid e.geometry.scratch cell.scratch
  have next : (v+1#64).toNat = v.toNat+1 := by
    rw [BitVec.toNat_add,show (1#64).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
  constructor
  · apply f.extend
    rw [store]
    unfold Memory.write16
    have lo := e.geometry.write_byte (.inr cell.scratch) (i := 0) (by decide)

    have hi := e.geometry.write_byte (.inr cell.scratch) (i := 1) (by decide)
    exact (frameByte _ _ _ lo).trans (frameByte _ _ _ hi)
  · rw [store,←cell.offset]
    funext j
    unfold Write.apply
    dsimp only
    split
    · next hit =>
        have cases : j = v.toNat ∨ j = (v+1#64).toNat := by omega
        rcases cases with rfl|rfl <;> rw [bytes_address] <;> apply UInt8.toNat_inj.mp <;>
          simp [Memory.write16,Memory.write8,Memory.read8,EthLib.Base.ByteOrder.toLE,Vector.getD,
            next,← BitVec.setWidth_ushiftRight_eq_extractLsb,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega : k < 2^64),
            Nat.mod_eq_of_lt small] <;> rfl
    · next hit =>
        unfold bytes Quic.HeapFree.ARM64.bytes
        split
        · next valid =>
            have ne : BitVec.ofNat 64 j ≠ v := by
              intro eq;have := congrArg BitVec.toNat eq;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt valid] at this;omega
            have ne' : BitVec.ofNat 64 j ≠ v+1#64 := by
              intro eq;have := congrArg BitVec.toNat eq;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt valid] at this;omega
            simp [Memory.read8,Memory.write16,Memory.write8,ne,ne']
        · rfl

end Quic.CertExts.ARM64
