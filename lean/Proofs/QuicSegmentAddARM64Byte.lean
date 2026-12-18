import Proofs.QuicSegmentAddARM64Header
import Proofs.QuicSegmentAddOctet


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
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

theorem bytes_address (m : Memory) (v : Address) :
    bytes m v.toNat = UInt8.ofBitVec (m.read8 v) := by
  simp [bytes,Quic.HeapFree.ARM64.bytes,v.isLt]

theorem saveByte (e : Loaded load a) {v : Address} {x : UInt8}
    (cell : inside a.b.arena v 1) (f : Framed a s)
    (store : t.mem = s.mem.write8 v x.toBitVec) :
    Framed a t ∧ bytes t.mem = putOctet (bytes s.mem) v x := by
  have ok := e.geometry.write_byte (.inr (.inl cell)) (i := 0) (by decide)
  rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at ok
  constructor
  · apply f.extend
    rw [store]
    exact frameByte _ _ _ ok
  · rw [store]
    funext j
    by_cases same : j = v.toNat
    · subst j
      rw [putOctet.eq,bytes_address]
      simp [Memory.read8,Memory.write8]
    · rw [putOctet.ne _ _ _ same]
      unfold bytes Quic.HeapFree.ARM64.bytes
      split
      · next small =>
          have ne : BitVec.ofNat 64 j ≠ v := by
            intro eq
            exact same (by rw [←eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small])
          simp [Memory.read8,Memory.write8,ne]
      · rfl


end Quic.SegmentAdd.ARM64
