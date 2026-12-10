import Proofs.QuicTlsHashARM64Save
namespace Quic.TlsHash.ARM64
open Arm64

theorem write8_lazy_false (m : Memory) (p a : BitVec 64) (b : BitVec 8)
    (h : m.isLazyFree a = false) : (m.write8 p b).isLazyFree a = false := by
  by_cases eq : a = p
  · subst a
    cases raw : m.rawPerm p <;> simp [Memory.isLazyFree, Memory.write8, raw]
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

theorem write8_noLazy (m : Memory) (p a : BitVec 64) (b : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree a n = true) : (m.write8 p b).allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
    refine ⟨?_, ih _ h.2⟩
    have no : m.isLazyFree a = false := by cases x : m.isLazyFree a <;> simp_all
    have out := write8_lazy_false m p a b no
    simp [out]

theorem write8_allPerm (m : Memory) (p a : BitVec 64) (b : BitVec 8) (f : Option Perm → Bool) (n : Nat) :
    (m.write8 p b).allPerm f a n = m.allPerm f a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write8_perm]
    rw [ih]

theorem write8_preserves_read (m : Memory) (p a : BitVec 64) (b : BitVec 8) (n : Nat)
    (h : m.canRead a n = true) : (m.write8 p b).canRead a n = true := by
  simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(write8_allPerm m p a b _ n).trans h.1, write8_noLazy m p a b n h.2⟩

theorem write64_preserves_read (m : Memory) (p a x : BitVec 64) (n : Nat)
    (h : m.canRead a n = true) : (m.write64 p x).canRead a n = true := by
  simp only [Memory.write64]
  repeat apply write8_preserves_read
  exact h

theorem save_first_preserves_read (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 96) 8 = true) (right : s.mem.canWrite (s.sp - 96 + 8) 8 = true)
    (q : BitVec 64) (n : Nat) (h : s.mem.canRead q n = true) :
    ((program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s).mem.canRead q n = true := by
  rw [save_first base s aligned left right]
  change ((s.mem.write64 (s.sp - 96) (s.readReg64 (.gpr 29))).write64 (s.sp - 96 + 8) (s.readReg64 .lr)).canRead q n = true
  exact write64_preserves_read _ _ _ _ _ (write64_preserves_read _ _ _ _ _ h)

theorem save_other_preserves_read (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true)
    (q : BitVec 64) (n : Nat) (h : s.mem.canRead q n = true) :
    (saveOther base s off a b).mem.canRead q n = true := by
  unfold saveOther
  rw [save_offset base s off a b aligned left right]
  change ((s.mem.write64 (s.sp + off) (s.readReg64 a)).write64 (s.sp + off + 8) (s.readReg64 b)).canRead q n = true
  exact write64_preserves_read _ _ _ _ _ (write64_preserves_read _ _ _ _ _ h)

theorem save_tail_preserves_read (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*n)) 8 = true)
    (q : BitVec 64) (n : Nat) (h : s.mem.canRead q n = true) :
    (saveTail base s).mem.canRead q n = true := by
  let s0 := (program base).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s
  have h0 := set_frame_pointer base s
  change s0.mem = s.mem ∧ s0.sp = s.sp ∧ s0.status = s.status ∧ s0.pc = s.pc + 4 ∧ s0.readReg64 .x0 = s.readReg64 .x0 at h0
  obtain ⟨m0, sp0, st0, pc0, x0⟩ := h0
  have lr0 : s0.mem.read64 (s0.sp + 8) = s.mem.read64 (s.sp + 8) := by rw [m0, sp0]
  have g0 : ∀ p n, s0.mem.canWrite p n = s.mem.canWrite p n := by intro p n; rw [m0]
  let s1 := saveOther base s0 16 (.gpr 19) (.gpr 20)
  have a1 : s0.spAligned = true := by simpa [State.spAligned, sp0] using aligned
  have l1 : s0.mem.canWrite (s0.sp + 16) 8 = true := by simpa [g0, sp0, BitVec.add_assoc] using grants 2 (by decide)
  have r1 : s0.mem.canWrite (s0.sp + 16 + 8) 8 = true := by simpa [g0, sp0, BitVec.add_assoc] using grants 3 (by decide)
  have h1 := save_other_keeps_lr base s0 16 (.gpr 19) (.gpr 20) (by simp) a1 l1 r1
  have g1 := save_other_grants base s0 16 (.gpr 19) (.gpr 20) a1 l1 r1
  change s1.mem.read64 (s1.sp + 8) = s0.mem.read64 (s0.sp + 8) ∧ s1.sp = s0.sp ∧ s1.status = s0.status ∧ s1.pc = s0.pc + 4 ∧ s1.readReg64 .x0 = s0.readReg64 .x0 at h1
  change ∀ p n, s1.mem.canWrite p n = s0.mem.canWrite p n at g1
  obtain ⟨lr1, sp1, st1, pc1, x1⟩ := h1
  have lr1 : s1.mem.read64 (s1.sp + 8) = s.mem.read64 (s.sp + 8) := lr1.trans lr0
  have sp1 : s1.sp = s.sp := sp1.trans sp0
  have st1 : s1.status = s.status := st1.trans st0
  have x1 : s1.readReg64 .x0 = s.readReg64 .x0 := x1.trans x0
  have g1 : ∀ p n, s1.mem.canWrite p n = s.mem.canWrite p n := by intro p n; rw [g1, g0]
  let s2 := saveOther base s1 32 (.gpr 21) (.gpr 22)
  have a2 : s1.spAligned = true := by simpa [State.spAligned, sp1] using aligned
  have l2 : s1.mem.canWrite (s1.sp + 32) 8 = true := by simpa [g1, sp1, BitVec.add_assoc] using grants 4 (by decide)
  have r2 : s1.mem.canWrite (s1.sp + 32 + 8) 8 = true := by simpa [g1, sp1, BitVec.add_assoc] using grants 5 (by decide)
  have h2 := save_other_keeps_lr base s1 32 (.gpr 21) (.gpr 22) (by simp) a2 l2 r2
  have g2 := save_other_grants base s1 32 (.gpr 21) (.gpr 22) a2 l2 r2
  change s2.mem.read64 (s2.sp + 8) = s1.mem.read64 (s1.sp + 8) ∧ s2.sp = s1.sp ∧ s2.status = s1.status ∧ s2.pc = s1.pc + 4 ∧ s2.readReg64 .x0 = s1.readReg64 .x0 at h2
  change ∀ p n, s2.mem.canWrite p n = s1.mem.canWrite p n at g2
  obtain ⟨lr2, sp2, st2, pc2, x2⟩ := h2
  have lr2 : s2.mem.read64 (s2.sp + 8) = s.mem.read64 (s.sp + 8) := lr2.trans lr1
  have sp2 : s2.sp = s.sp := sp2.trans sp1
  have st2 : s2.status = s.status := st2.trans st1
  have x2 : s2.readReg64 .x0 = s.readReg64 .x0 := x2.trans x1
  have g2 : ∀ p n, s2.mem.canWrite p n = s.mem.canWrite p n := by intro p n; rw [g2, g1]
  let s3 := saveOther base s2 48 (.gpr 23) (.gpr 24)
  have a3 : s2.spAligned = true := by simpa [State.spAligned, sp2] using aligned
  have l3 : s2.mem.canWrite (s2.sp + 48) 8 = true := by simpa [g2, sp2, BitVec.add_assoc] using grants 6 (by decide)
  have r3 : s2.mem.canWrite (s2.sp + 48 + 8) 8 = true := by simpa [g2, sp2, BitVec.add_assoc] using grants 7 (by decide)
  have h3 := save_other_keeps_lr base s2 48 (.gpr 23) (.gpr 24) (by simp) a3 l3 r3
  have g3 := save_other_grants base s2 48 (.gpr 23) (.gpr 24) a3 l3 r3
  change s3.mem.read64 (s3.sp + 8) = s2.mem.read64 (s2.sp + 8) ∧ s3.sp = s2.sp ∧ s3.status = s2.status ∧ s3.pc = s2.pc + 4 ∧ s3.readReg64 .x0 = s2.readReg64 .x0 at h3
  change ∀ p n, s3.mem.canWrite p n = s2.mem.canWrite p n at g3
  obtain ⟨lr3, sp3, st3, pc3, x3⟩ := h3
  have lr3 : s3.mem.read64 (s3.sp + 8) = s.mem.read64 (s.sp + 8) := lr3.trans lr2
  have sp3 : s3.sp = s.sp := sp3.trans sp2
  have st3 : s3.status = s.status := st3.trans st2
  have x3 : s3.readReg64 .x0 = s.readReg64 .x0 := x3.trans x2
  have g3 : ∀ p n, s3.mem.canWrite p n = s.mem.canWrite p n := by intro p n; rw [g3, g2]
  let s4 := saveOther base s3 64 (.gpr 25) (.gpr 26)
  have a4 : s3.spAligned = true := by simpa [State.spAligned, sp3] using aligned
  have l4 : s3.mem.canWrite (s3.sp + 64) 8 = true := by simpa [g3, sp3, BitVec.add_assoc] using grants 8 (by decide)
  have r4 : s3.mem.canWrite (s3.sp + 64 + 8) 8 = true := by simpa [g3, sp3, BitVec.add_assoc] using grants 9 (by decide)
  have h4 := save_other_keeps_lr base s3 64 (.gpr 25) (.gpr 26) (by simp) a4 l4 r4
  have g4 := save_other_grants base s3 64 (.gpr 25) (.gpr 26) a4 l4 r4
  change s4.mem.read64 (s4.sp + 8) = s3.mem.read64 (s3.sp + 8) ∧ s4.sp = s3.sp ∧ s4.status = s3.status ∧ s4.pc = s3.pc + 4 ∧ s4.readReg64 .x0 = s3.readReg64 .x0 at h4
  change ∀ p n, s4.mem.canWrite p n = s3.mem.canWrite p n at g4
  obtain ⟨lr4, sp4, st4, pc4, x4⟩ := h4
  have lr4 : s4.mem.read64 (s4.sp + 8) = s.mem.read64 (s.sp + 8) := lr4.trans lr3
  have sp4 : s4.sp = s.sp := sp4.trans sp3
  have st4 : s4.status = s.status := st4.trans st3
  have x4 : s4.readReg64 .x0 = s.readReg64 .x0 := x4.trans x3
  have g4 : ∀ p n, s4.mem.canWrite p n = s.mem.canWrite p n := by intro p n; rw [g4, g3]
  let s5 := saveOther base s4 80 (.gpr 27) (.gpr 28)
  have a5 : s4.spAligned = true := by simpa [State.spAligned, sp4] using aligned
  have l5 : s4.mem.canWrite (s4.sp + 80) 8 = true := by simpa [g4, sp4, BitVec.add_assoc] using grants 10 (by decide)
  have r5 : s4.mem.canWrite (s4.sp + 80 + 8) 8 = true := by simpa [g4, sp4, BitVec.add_assoc] using grants 11 (by decide)
  have h5 := save_other_keeps_lr base s4 80 (.gpr 27) (.gpr 28) (by simp) a5 l5 r5
  have g5 := save_other_grants base s4 80 (.gpr 27) (.gpr 28) a5 l5 r5
  have read0 : s0.mem.canRead q n = true := by rw [m0]; exact h
  have read1 : s1.mem.canRead q n = true := save_other_preserves_read base s0 16 (.gpr 19) (.gpr 20) a1 l1 r1 q n read0
  have read2 : s2.mem.canRead q n = true := save_other_preserves_read base s1 32 (.gpr 21) (.gpr 22) a2 l2 r2 q n read1
  have read3 : s3.mem.canRead q n = true := save_other_preserves_read base s2 48 (.gpr 23) (.gpr 24) a3 l3 r3 q n read2
  have read4 : s4.mem.canRead q n = true := save_other_preserves_read base s3 64 (.gpr 25) (.gpr 26) a4 l4 r4 q n read3
  have read5 : s5.mem.canRead q n = true := save_other_preserves_read base s4 80 (.gpr 27) (.gpr 28) a5 l5 r5 q n read4
  exact read5

theorem save_prologue_preserves_read (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (q : BitVec 64) (n : Nat) (h : s.mem.canRead q n = true) :
    (savePrologue base s).mem.canRead q n = true := by
  have left : s.mem.canWrite (s.sp - 96) 8 = true := by simpa using grants 0 (by decide)
  have right : s.mem.canWrite (s.sp - 96 + 8) 8 = true := by simpa using grants 1 (by decide)
  let first := (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s
  have h := save_link_first base s aligned left right
  change first.sp = _ ∧ first.mem.read64 (first.sp + 8) = _ ∧ first.readReg64 .x0 = _ ∧
    first.status = _ ∧ first.pc = _ at h
  obtain ⟨sp, lr, x, st, pc⟩ := h
  have g := save_first_grants base s aligned left right
  change ∀ p n, first.mem.canWrite p n = s.mem.canWrite p n at g
  have falign : first.spAligned = true := by simpa [State.spAligned, State.writeReg64, sp] using frameAligned
  have fg : ∀ n : Nat, n < 12 → first.mem.canWrite (first.sp + BitVec.ofNat 64 (8*n)) 8 = true := by
    intro n hn
    rw [g, sp]
    exact grants n hn
  have firstRead : first.mem.canRead q n = true := save_first_preserves_read base s aligned left right q n h
  exact save_tail_preserves_read base first falign fg q n firstRead
end Quic.TlsHash.ARM64
