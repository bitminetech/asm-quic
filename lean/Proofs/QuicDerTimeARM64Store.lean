import Proofs.QuicDerTimeARM64Advance
import Proofs.QuicDerTimeStore

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


theorem byteAt (m : Memory) (a : Address) :
    bytes m a.toNat = UInt8.ofBitVec (m.read8 a) :=
  Quic.StreamAdvance.ARM64.bytes_address m a
private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Address)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, Quic.StreamAdvance.ARM64.perm_write8, ih]

@[simp] theorem writable_write32 (m : Memory) (a q : Address) (v : BitVec 32) (n : Nat) :
    (m.write32 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write32, allPerm_write8]

@[simp] theorem writable_write64 (m : Memory) (a q v : Address) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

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


theorem copyByte (mem : Memory) (src dst : Address) :
    bytes (mem.write8 dst (mem.read8 src)) = transfer (bytes mem) src dst 1 := by
  funext j
  by_cases same : j = dst.toNat
  · subst j
    rw [transfer,if_pos (by omega),Nat.sub_self,Nat.add_zero,
      byteAt,byteAt]
    simp [Memory.read8,Memory.write8]
  · rw [transfer,if_neg (by omega)]
    unfold bytes Quic.HeapFree.ARM64.bytes
    split
    · next small =>
        have ne : BitVec.ofNat 64 j ≠ dst := by
          intro eq
          exact same (by rw [←eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small])
        simp [Memory.read8,Memory.write8,ne]
    · rfl

theorem frameByte (f : Framed a s) (v : Address) (b : BitVec 8)
    (ok : Writable os.profile (buffers a) v) (eq : t.mem = s.mem.write8 v b) : Framed a t := by
  apply f.extend
  rw [eq]
  refine ⟨?_,fun q => Quic.StreamAdvance.ARM64.perm_write8 _ _ _ _,fun q n => readable_write8 _ _ _ _ _⟩
  intro q out
  have ne : q ≠ v := by intro h; exact out (h.symm ▸ ok)
  simp [Memory.read8,Memory.write8,ne]

end Quic.DerTime.ARM64
