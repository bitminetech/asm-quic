import Proofs.QuicTlsHashARM64SaveRegs
namespace Quic.TlsHash.ARM64
open Arm64

def tailMemory (s : State) (base : BitVec 64) : Nat → Memory
  | 0 => s.mem
  | n+1 => ((tailMemory s base n).write64 (slot base (2*n+2)) (s.readReg64 (saveOrder (n+1)).1)).write64
      (slot base (2*n+3)) (s.readReg64 (saveOrder (n+1)).2)

theorem save_tail_memory (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*n)) 8 = true) :
    (saveTail base s).mem = tailMemory s s.sp 5 := by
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
  have m1 := save_other_memory base s0 16 (.gpr 19) (.gpr 20) a1 l1 r1
  change s1.mem = _ at m1
  have reg1 : ∀ r, s1.readReg64 r = s0.readReg64 r := fun r => save_other_registers base s0 16 (.gpr 19) (.gpr 20) r a1 l1 r1
  have m2 := save_other_memory base s1 32 (.gpr 21) (.gpr 22) a2 l2 r2
  change s2.mem = _ at m2
  have reg2 : ∀ r, s2.readReg64 r = s1.readReg64 r := fun r => save_other_registers base s1 32 (.gpr 21) (.gpr 22) r a2 l2 r2
  have m3 := save_other_memory base s2 48 (.gpr 23) (.gpr 24) a3 l3 r3
  change s3.mem = _ at m3
  have reg3 : ∀ r, s3.readReg64 r = s2.readReg64 r := fun r => save_other_registers base s2 48 (.gpr 23) (.gpr 24) r a3 l3 r3
  have m4 := save_other_memory base s3 64 (.gpr 25) (.gpr 26) a4 l4 r4
  change s4.mem = _ at m4
  have reg4 : ∀ r, s4.readReg64 r = s3.readReg64 r := fun r => save_other_registers base s3 64 (.gpr 25) (.gpr 26) r a4 l4 r4
  have m5 := save_other_memory base s4 80 (.gpr 27) (.gpr 28) a5 l5 r5
  change s5.mem = _ at m5
  have reg5 : ∀ r, s5.readReg64 r = s4.readReg64 r := fun r => save_other_registers base s4 80 (.gpr 27) (.gpr 28) r a5 l5 r5
  change s5.mem = tailMemory s s.sp 5
  simp only [tailMemory, saveOrder, slot, Nat.reduceMul, Nat.reduceAdd]
  simp only [m5, m4, m3, m2, m1, m0, sp4, sp3, sp2, sp1, sp0,
    reg4, reg3, reg2, reg1]
  simp [s0, add_imm, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
end Quic.TlsHash.ARM64
