import Expected.QuicShellSockaddrARM64

namespace Quic.ShellSockaddr.ARM64

open Arm64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def Writable (b : Buffers) (p : Address) : Prop := Within b.output 32 p ∨ Within b.length 8 p

structure Frame (b : Buffers) (first last : Memory) : Prop where
  outside : ∀ p, ¬ Writable b p → last.cells p = first.cells p
  perms : ∀ p, last.perm p = first.perm p
  nonLazy : ∀ p, first.isLazyFree p = false → last.isLazyFree p = false

theorem Frame.refl (b : Buffers) (m : Memory) : Frame b m m :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩

theorem Frame.byte {b first last} (f : Frame b first last) (p : Address) (v : BitVec 8)
    (touch : Writable b p) : Frame b first (last.write8 p v) := by
  constructor
  · intro a no
    have neq : a ≠ p := fun eq => no (eq ▸ touch)
    simpa only [Memory.write8, neq, if_false] using f.outside a no
  · intro a
    by_cases eq : a = p
    · subst a
      rw [← f.perms p]
      cases h : last.cells p with
      | none => simp [Memory.write8, Memory.rawPerm, Memory.perm, h]
      | some pair =>
        rcases pair with ⟨perm, value⟩
        cases perm <;> simp [Memory.write8, Memory.rawPerm, Memory.perm, Perm.rwx, h]
    · rw [← f.perms a]
      simp only [Memory.perm, Memory.write8, eq, if_false]
  · intro a free
    by_cases eq : a = p
    · subst a
      unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
      simp only [ite_true]
      cases h : last.cells p with
      | none => rfl
      | some cell =>
        rcases cell with ⟨perm, byte⟩
        cases perm <;> rfl
    · simpa [Memory.isLazyFree, Memory.write8, eq] using f.nonLazy a free

theorem withinOffset (p : Address) {off n i : Nat} (hi : i < n) (fit : off+n ≤ 32) :
    Within p 32 ((p+BitVec.ofNat 64 off) + BitVec.ofNat 64 i) := by
  refine ⟨off+i, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem Frame.writeSized {b first last} (f : Frame b first last) (p : Address)
    (sz : MemWidth) (v : Address)
    (grant : ∀ i, i < sz.bytes → Writable b (p + BitVec.ofNat 64 i)) :
    Frame b first (last.writeSized sz p v) := by
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64]
  · apply f.byte
    simpa using grant 0 (by decide)
  · apply (f.byte _ _ (grant 0 (by decide))).byte
    exact grant 1 (by decide)
  · apply (((f.byte _ _ (grant 0 (by decide))).byte _ _ (grant 1 (by decide))).byte _ _
      (grant 2 (by decide))).byte
    exact grant 3 (by decide)
  · apply (((((((f.byte _ _ (grant 0 (by decide))).byte _ _ (grant 1 (by decide))).byte _ _
      (grant 2 (by decide))).byte _ _ (grant 3 (by decide))).byte _ _ (grant 4 (by decide))).byte _ _
      (grant 5 (by decide))).byte _ _ (grant 6 (by decide))).byte
    exact grant 7 (by decide)

theorem Frame.output {b first last} (f : Frame b first last)
    (off : Nat) (sz : MemWidth) (v : Address) (fit : off+sz.bytes ≤ 32) :
    Frame b first (last.writeSized sz (b.output+BitVec.ofNat 64 off) v) :=
  f.writeSized _ _ _ (fun _ hi => Or.inl (withinOffset b.output hi fit))

theorem Frame.length {b first last} (f : Frame b first last) (v : Address) :
    Frame b first (last.write64 b.length v) :=
  f.writeSized b.length .X64 v (fun i hi => Or.inr ⟨i, hi, rfl⟩)

theorem allPerm_congr {first last : Memory} (p : Address) (n : Nat) (check : Option Perm → Bool)
    (perms : ∀ i, i < n → last.perm (p+BitVec.ofNat 64 i) = first.perm (p+BitVec.ofNat 64 i)) :
    last.allPerm check p n = first.allPerm check p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : last.perm p = first.perm p := by simpa using perms 0 (by omega)
    have tail : last.allPerm check (p+1#64) n = first.allPerm check (p+1#64) n := by
      apply ih
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using perms (1+i) (by omega)
    simp [Memory.allPerm, head, tail]

theorem noLazy_congr {first last : Memory} (p : Address) (n : Nat)
    (cells : ∀ i, i < n → last.cells (p+BitVec.ofNat 64 i) = first.cells (p+BitVec.ofNat 64 i)) :
    last.allNoLazyFree p n = first.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : last.cells p = first.cells p := by simpa using cells 0 (by omega)
    have tail : last.allNoLazyFree (p+1#64) n = first.allNoLazyFree (p+1#64) n := by
      apply ih
      intro i hi
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using cells (1+i) (by omega)
    simp [Memory.allNoLazyFree, Memory.isLazyFree, head, tail]

theorem Frame.canWrite {b first last} (f : Frame b first last) (p : Address) (n : Nat) :
    last.canWrite p n = first.canWrite p n :=
  allPerm_congr p n _ (fun _ _ => f.perms _)

theorem Frame.canExec {b first last} (f : Frame b first last) (p : Address) (n : Nat) :
    last.canExec p n = first.canExec p n :=
  allPerm_congr p n _ (fun _ _ => f.perms _)

theorem Frame.readable {b first last} (f : Frame b first last) (p : Address) (n : Nat)
    (ok : first.canRead p n = true) : last.canRead p n = true := by
  simp only [Memory.canRead, Bool.and_eq_true] at ok ⊢
  refine ⟨(allPerm_congr p n _ (fun _ _ => f.perms _)).trans ok.1,?_⟩
  have free := ok.2
  clear ok
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at free ⊢
    exact ⟨f.nonLazy _ free.1, ih _ free.2⟩

theorem Frame.canRead {b first last} (f : Frame b first last) (p : Address) (n : Nat)
    (safe : ∀ a, Within p n a → ¬ Writable b a) :
    last.canRead p n = first.canRead p n := by
  unfold Memory.canRead
  rw [allPerm_congr p n _ (fun _ _ => f.perms _),
    noLazy_congr p n (fun i hi => f.outside _ (safe _ ⟨i, hi, rfl⟩))]

theorem Frame.readSized {b first last} (f : Frame b first last) (p : Address) (sz : MemWidth)
    (safe : ∀ a, Within p sz.bytes a → ¬ Writable b a) :
    last.readSized sz false p = first.readSized sz false p := by
  have eq (i : Nat) (hi : i < sz.bytes) :
      last.read8 (p+BitVec.ofNat 64 i) = first.read8 (p+BitVec.ofNat 64 i) := by
    unfold Memory.read8
    rw [f.outside _ (safe _ ⟨i, hi, rfl⟩)]
  cases sz
  · simp [Memory.readSized, show last.read8 p = first.read8 p by simpa using eq 0 (by decide)]
  · simp only [Memory.readSized, Memory.read16, eq 0 (by decide), eq 1 (by decide)]
  · simp only [Memory.readSized, Memory.read32, eq 0 (by decide), eq 1 (by decide),
      eq 2 (by decide), eq 3 (by decide)]
  · simp only [Memory.readSized, Memory.read64, eq 0 (by decide), eq 1 (by decide),
      eq 2 (by decide), eq 3 (by decide), eq 4 (by decide), eq 5 (by decide), eq 6 (by decide),
      eq 7 (by decide)]

end Quic.ShellSockaddr.ARM64
