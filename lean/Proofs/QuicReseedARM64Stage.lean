import Proofs.QuicMessageHashARM64Keep
import Proofs.QuicReseedARM64Fetch
import Proofs.QuicReseedARM64Scalar
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Quic.TPWrite.ARM64.Access (Retained keep store64)
open Quic.MessageHash.ARM64 (callerKeeps writable)

variable {m n : Memory} {i j k : Nat} {v : Address}

theorem minusNat (a : Address) (i : Nat) (lo : i ≤ a.toNat) :
    (a - BitVec.ofNat 64 i).toNat = a.toNat-i := by
  have eq : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub_of_le (show (BitVec.ofNat 64 i).toNat ≤ a.toNat by rw [eq];exact lo),eq]

theorem offsetNat (a : Address) (i : Nat) (hi : a.toNat+i < 2^64) :
    (offset a i).toNat = a.toNat+i := by
  rw [offset,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt hi]

theorem savedNat (e : Entry base delta s) : (saved s).toNat = s.sp.toNat - 96 :=
  minusNat s.sp 96 (by have := e.room;omega)

theorem blockNat (e : Entry base delta s) : (block s).toNat = s.sp.toNat - 192 :=
  minusNat s.sp 192 (by have := e.room;omega)

theorem savedSlot (e : Entry base delta s) (hi : i < 96) :
    (offset (saved s) i).toNat = s.sp.toNat - 96 + i := by
  have := e.room
  rw [offsetNat _ _ (by rw [savedNat e];omega),savedNat e]

theorem blockSlot (e : Entry base delta s) (hi : i < 96) :
    (offset (block s) i).toNat = s.sp.toNat - 192 + i := by
  have := e.room
  rw [offsetNat _ _ (by rw [blockNat e];omega),blockNat e]

theorem spMod (e : Entry base delta s) : s.sp.toNat % 16 = 0 := by
  have h : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp e.aligned
  have lo := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at lo
  exact (Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4).symm.trans lo

theorem aligned {t : State} (h : t.sp.toNat % 16 = 0) : t.spAligned = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod t.sp.toNat 4).trans h

theorem alignSave (e : Entry base delta s) : (s.writeReg64 .sp (s.sp-96)).spAligned = true := by
  apply aligned
  change (saved s).toNat % 16 = 0
  rw [savedNat e];have := spMod e;omega

theorem saveSep (e : Entry base delta s) (h : free s a) (hi : i < 96) :
    a ≠ offset (saved s) i := by
  intro eq
  rw [eq] at h
  unfold free at h
  rw [savedSlot e hi] at h
  have := e.room;omega

theorem prologue (e : Entry base delta s) :
    ObservedReplay (program base) s (saveTrace base s.sp) (savePrologue base s) :=
  save_prologue_observed base s e.aligned (alignSave e) e.saveW e.running e.pc (saveImage e)
    (fun i hi _ hj => saveSep e (e.codeFree i (by omega)).1 hj)

theorem savedOutside (e : Entry base delta s) (h : free s a) :
    (savedMemory s (saved s) 6).cells a = s.mem.cells a := by
  change (savedMemory s (s.sp-96) 6).cells a = _
  rw [← save_prologue_memory base s e.aligned (alignSave e) e.saveW]
  exact save_prologue_outside _ _ _ e.aligned (alignSave e) e.saveW (fun _ hi => saveSep e h hi)

def packed (s : State) (j : Nat) := packedWord s.mem.read64 (key s) (entropy s) j

structure Staged (s : State) (m : Memory) (n : Nat) : Prop where
  rights : Retained s.mem m
  frame : ∀ p, (∀ i < 88, p ≠ offset (block s) i) → m.cells p = (savedMemory s (saved s) 6).cells p
  words : ∀ i < n, m.read64 (slotAddr (block s) i) = packed s i

theorem start (e : Entry base delta s) : Staged s (savePrologue base s).mem 0 :=
  ⟨callerKeeps (prologue e),fun p _ => congrArg (fun m : Memory => m.cells p)
    (save_prologue_memory base s e.aligned (alignSave e) e.saveW),fun _ hj => (Nat.not_lt_zero _ hj).elim⟩

theorem Staged.push (h : Staged s m i) (hi : i < 11) (eq : v = packed s i) :
    Staged s (m.write64 (slotAddr (block s) i) v) (i+1) := by
  refine ⟨store64 h.rights,?_,?_⟩
  · intro p away
    refine Eq.trans (write64_outside _ _ _ _ ?_) (h.frame _ away)
    intro k hk same
    apply away (8*i+k) (by omega)
    exact same.trans (plus _ _ _)
  · intro j hj
    by_cases hit : j = i
    · subst j; exact (word_roundtrip _ _ _).trans eq
    exact (slot_read_after_other_write m (block s) j i v hit (by omega) (by omega)).trans (h.words j (by omega))

theorem Staged.away (h : Staged s m i) (e : Entry base delta s) (outside : free s p) :
    m.cells p = s.mem.cells p := by
  refine Eq.trans (h.frame p ?_) (savedOutside e outside)
  intro j hj eq
  unfold free at outside
  rw [eq,blockSlot e (by omega)] at outside
  have := e.room;omega

theorem Staged.source (h : Staged s m i) (e : Entry base delta s)
    (apart : ∀ k < 32, free s (offset a k)) (hj : j < 4) :
    m.read64 (slotAddr a j) = s.mem.read64 (slotAddr a j) := by
  apply read64_agrees
  intro k hk
  apply h.away e
  change free s (offset (offset a (8*j)) k)
  rw [plus]
  exact apart _ (by omega)

end Quic.Reseed.ARM64
