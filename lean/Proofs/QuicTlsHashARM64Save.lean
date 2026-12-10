import Proofs.QuicTlsHashARM64Frame
import Proofs.QuicTlsHashARM64Call
import Std.Tactic.BVDecide
namespace Quic.TlsHash.ARM64
open Arm64
set_option maxRecDepth 10000 in
theorem word_roundtrip (m : Memory) (a x : BitVec 64) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem save_link_first (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 96#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true) :
    let t := (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s
    t.sp = s.sp - 96 ∧ t.mem.read64 (t.sp + 8) = s.readReg64 .lr ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.status = s.status ∧ t.pc = s.pc + 4 := by
  rw [save_first base s aligned left right]
  simp [savePair, State.advancePC, State.writeReg64, State.readReg64, State.setMem,
    RegFile.read, word_roundtrip]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem save16_keeps_lr (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + 16) 8 = true)
    (right : s.mem.canWrite (s.sp + 16 + 8) 8 = true) :
    let t := (program base).evalInst (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s
    t.mem.read64 (t.sp + 8) = s.mem.read64 (s.sp + 8) := by
  rw [save_offset base s 16 (.gpr 19) (.gpr 20) aligned left right]
  simp [savePair, State.advancePC, State.setMem, Memory.read64, Memory.write64,
    Memory.read8, Memory.write8, BitVec.add_assoc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem save_other_keeps_lr (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (offset : off = 16 ∨ off = 32 ∨ off = 48 ∨ off = 64 ∨ off = 80)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    let t := (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s
    t.mem.read64 (t.sp + 8) = s.mem.read64 (s.sp + 8) ∧
      t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + 4 ∧
      t.readReg64 .x0 = s.readReg64 .x0 := by
  rw [save_offset base s off a b aligned left right]
  rcases offset with rfl | rfl | rfl | rfl | rfl <;>
    simp [savePair, State.advancePC, State.setMem, State.readReg64, Memory.read64, Memory.write64,
      Memory.read8, Memory.write8, BitVec.add_assoc]

theorem write8_perm (m : Memory) (p a : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem write64_perm (m : Memory) (p a x : BitVec 64) :
    (m.write64 p x).perm a = m.perm a := by
  simp only [Memory.write64, write8_perm]

theorem write64_allPerm (m : Memory) (p a x : BitVec 64) (f : Option Perm → Bool) (n : Nat) :
    (m.write64 p x).allPerm f a n = m.allPerm f a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write64_perm]
    rw [ih]

theorem write64_canWrite (m : Memory) (p a x : BitVec 64) (n : Nat) :
    (m.write64 p x).canWrite a n = m.canWrite a n := by
  exact write64_allPerm m p a x _ n

theorem save_other_grants (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    let t := (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s
    ∀ p n, t.mem.canWrite p n = s.mem.canWrite p n := by
  rw [save_offset base s off a b aligned left right]
  simp [savePair, State.advancePC, State.setMem, write64_canWrite]

theorem set_frame_pointer (base : BitVec 64) (s : State) :
    let t := (program base).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.pc = s.pc + 4 ∧
      t.readReg64 .x0 = s.readReg64 .x0 := by
  rw [add_imm]
  simp [State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

theorem save_tail (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*n)) 8 = true) :
    let t := saveTail base s
    t.mem.read64 (t.sp + 8) = s.mem.read64 (s.sp + 8) ∧ t.sp = s.sp ∧
      t.status = s.status ∧ t.pc = s.pc + 24 ∧ t.readReg64 .x0 = s.readReg64 .x0 := by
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
  change s5.mem.read64 (s5.sp + 8) = s4.mem.read64 (s4.sp + 8) ∧ s5.sp = s4.sp ∧ s5.status = s4.status ∧ s5.pc = s4.pc + 4 ∧ s5.readReg64 .x0 = s4.readReg64 .x0 at h5
  change ∀ p n, s5.mem.canWrite p n = s4.mem.canWrite p n at g5
  obtain ⟨lr5, sp5, st5, pc5, x5⟩ := h5
  have lr5 : s5.mem.read64 (s5.sp + 8) = s.mem.read64 (s.sp + 8) := lr5.trans lr4
  have sp5 : s5.sp = s.sp := sp5.trans sp4
  have st5 : s5.status = s.status := st5.trans st4
  have x5 : s5.readReg64 .x0 = s.readReg64 .x0 := x5.trans x4
  have g5 : ∀ p n, s5.mem.canWrite p n = s.mem.canWrite p n := by intro p n; rw [g5, g4]
  change s5.mem.read64 (s5.sp + 8) = _ ∧ s5.sp = _ ∧ s5.status = _ ∧ s5.pc = _ ∧ s5.readReg64 .x0 = _
  refine ⟨lr5, sp5, st5, ?_, x5⟩
  rw [pc5, pc4, pc3, pc2, pc1, pc0]
  simp [BitVec.add_assoc]

theorem save_first_grants (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 96#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true) :
    let t := (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s
    ∀ p n, t.mem.canWrite p n = s.mem.canWrite p n := by
  rw [save_first base s aligned left right]
  simp [savePair, State.advancePC, State.setMem, State.writeReg64, write64_canWrite]

theorem save_prologue (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true) :
    let t := savePrologue base s
    t.sp = s.sp - 96 ∧ t.mem.read64 (t.sp + 8) = s.readReg64 .lr ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.status = s.status ∧ t.pc = s.pc + 28 := by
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
  have tail := save_tail base first falign fg
  change (saveTail base first).mem.read64 ((saveTail base first).sp + 8) = _ ∧ _ at tail
  obtain ⟨tlr, tsp, tst, tpc, tx⟩ := tail
  change (saveTail base first).sp = _ ∧ (saveTail base first).mem.read64 ((saveTail base first).sp + 8) = _ ∧ _
  refine ⟨tsp.trans sp, tlr.trans lr, tx.trans x, tst.trans st, ?_⟩
  change (saveTail base first).pc = s.pc + 28
  rw [tpc, pc]
  simp [BitVec.add_assoc]
end Quic.TlsHash.ARM64
