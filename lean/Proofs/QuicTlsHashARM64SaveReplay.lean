import Proofs.QuicTlsHashARM64Observed
import Proofs.QuicTlsHashARM64SaveOutside
import Proofs.QuicTlsHashARM64Memory
namespace Quic.TlsHash.ARM64
open Arm64
theorem save_tail_observed (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base + 4) (image : SaveTailImage base s.mem)
    (separate : ∀ i < 24, ∀ j < 96, base + 4 + BitVec.ofNat 64 i ≠ s.sp + BitVec.ofNat 64 j) :
    ObservedReplay (program base) s (saveTailTrace base s.sp) (saveTail base s) := by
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
  have c0 (q : BitVec 64) : s0.mem.cells q = s.mem.cells q := by rw [m0]
  have c1 (q : BitVec 64) (outside : ∀ k < 96, q ≠ s.sp + BitVec.ofNat 64 k) : s1.mem.cells q = s.mem.cells q := by
    have step : s1.mem.cells q = s0.mem.cells q := by
      apply save_other_outside base s0 16 q (.gpr 19) (.gpr 20) a1 l1 r1
      · intro k hk; simpa [sp0, BitVec.ofNat_add, BitVec.add_assoc] using outside (16 + k) (by omega)
      · intro k hk; simpa [sp0, BitVec.ofNat_add, BitVec.add_assoc] using outside (24 + k) (by omega)
    exact step.trans (c0 q)
  have c2 (q : BitVec 64) (outside : ∀ k < 96, q ≠ s.sp + BitVec.ofNat 64 k) : s2.mem.cells q = s.mem.cells q := by
    have step : s2.mem.cells q = s1.mem.cells q := by
      apply save_other_outside base s1 32 q (.gpr 21) (.gpr 22) a2 l2 r2
      · intro k hk; simpa [sp1, BitVec.ofNat_add, BitVec.add_assoc] using outside (32 + k) (by omega)
      · intro k hk; simpa [sp1, BitVec.ofNat_add, BitVec.add_assoc] using outside (40 + k) (by omega)
    exact step.trans (c1 q outside)
  have c3 (q : BitVec 64) (outside : ∀ k < 96, q ≠ s.sp + BitVec.ofNat 64 k) : s3.mem.cells q = s.mem.cells q := by
    have step : s3.mem.cells q = s2.mem.cells q := by
      apply save_other_outside base s2 48 q (.gpr 23) (.gpr 24) a3 l3 r3
      · intro k hk; simpa [sp2, BitVec.ofNat_add, BitVec.add_assoc] using outside (48 + k) (by omega)
      · intro k hk; simpa [sp2, BitVec.ofNat_add, BitVec.add_assoc] using outside (56 + k) (by omega)
    exact step.trans (c2 q outside)
  have c4 (q : BitVec 64) (outside : ∀ k < 96, q ≠ s.sp + BitVec.ofNat 64 k) : s4.mem.cells q = s.mem.cells q := by
    have step : s4.mem.cells q = s3.mem.cells q := by
      apply save_other_outside base s3 64 q (.gpr 25) (.gpr 26) a4 l4 r4
      · intro k hk; simpa [sp3, BitVec.ofNat_add, BitVec.add_assoc] using outside (64 + k) (by omega)
      · intro k hk; simpa [sp3, BitVec.ofNat_add, BitVec.add_assoc] using outside (72 + k) (by omega)
    exact step.trans (c3 q outside)
  have c5 (q : BitVec 64) (outside : ∀ k < 96, q ≠ s.sp + BitVec.ofNat 64 k) : s5.mem.cells q = s.mem.cells q := by
    have step : s5.mem.cells q = s4.mem.cells q := by
      apply save_other_outside base s4 80 q (.gpr 27) (.gpr 28) a5 l5 r5
      · intro k hk; simpa [sp4, BitVec.ofNat_add, BitVec.add_assoc] using outside (80 + k) (by omega)
      · intro k hk; simpa [sp4, BitVec.ofNat_add, BitVec.add_assoc] using outside (88 + k) (by omega)
    exact step.trans (c4 q outside)
  have e0 : ObservedStep (program base) s (observe (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s s0) s0 := by
    apply ObservedStep.exec running ?_ rfl
    rw [pc]
    exact image.fp
  have p0 : s0.pc = base + 8 := by rw [pc0, pc]; simp [BitVec.add_assoc]
  have e1 : ObservedStep (program base) s0 (observe (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s0 s1) s1 := by
    apply ObservedStep.exec (by rw [st0]; exact running) ?_ rfl
    rw [p0]
    have eq := fetch_agrees s.mem s0.mem base (base + 8) (by
      intro k hk
      exact c0 _
    )
    rw [eq]
    exact image.save1
  have p1 : s1.pc = base + 12 := by rw [pc1, pc0, pc]; simp [BitVec.add_assoc]
  have e2 : ObservedStep (program base) s1 (observe (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) s1 s2) s2 := by
    apply ObservedStep.exec (by rw [st1]; exact running) ?_ rfl
    rw [p1]
    have eq := fetch_agrees s.mem s1.mem base (base + 12) (by
      intro k hk
      apply c1
      intro z hz
      have apart := separate (8 + k) (by omega) z hz
      have addEq : (4#64) + (8#64 + BitVec.ofNat 64 k) = 12#64 + BitVec.ofNat 64 k := by rw [← BitVec.add_assoc]; rfl
      simp only [BitVec.ofNat_add, BitVec.add_assoc] at apart
      change base + (4#64 + (8#64 + BitVec.ofNat 64 k)) ≠ s.sp + BitVec.ofNat 64 z at apart
      rw [addEq] at apart
      simpa [BitVec.add_assoc] using apart)
    rw [eq]
    exact image.save2
  have p2 : s2.pc = base + 16 := by rw [pc2, pc1, pc0, pc]; simp [BitVec.add_assoc]
  have e3 : ObservedStep (program base) s2 (observe (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) s2 s3) s3 := by
    apply ObservedStep.exec (by rw [st2]; exact running) ?_ rfl
    rw [p2]
    have eq := fetch_agrees s.mem s2.mem base (base + 16) (by
      intro k hk
      apply c2
      intro z hz
      have apart := separate (12 + k) (by omega) z hz
      have addEq : (4#64) + (12#64 + BitVec.ofNat 64 k) = 16#64 + BitVec.ofNat 64 k := by rw [← BitVec.add_assoc]; rfl
      simp only [BitVec.ofNat_add, BitVec.add_assoc] at apart
      change base + (4#64 + (12#64 + BitVec.ofNat 64 k)) ≠ s.sp + BitVec.ofNat 64 z at apart
      rw [addEq] at apart
      simpa [BitVec.add_assoc] using apart)
    rw [eq]
    exact image.save3
  have p3 : s3.pc = base + 20 := by rw [pc3, pc2, pc1, pc0, pc]; simp [BitVec.add_assoc]
  have e4 : ObservedStep (program base) s3 (observe (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) s3 s4) s4 := by
    apply ObservedStep.exec (by rw [st3]; exact running) ?_ rfl
    rw [p3]
    have eq := fetch_agrees s.mem s3.mem base (base + 20) (by
      intro k hk
      apply c3
      intro z hz
      have apart := separate (16 + k) (by omega) z hz
      have addEq : (4#64) + (16#64 + BitVec.ofNat 64 k) = 20#64 + BitVec.ofNat 64 k := by rw [← BitVec.add_assoc]; rfl
      simp only [BitVec.ofNat_add, BitVec.add_assoc] at apart
      change base + (4#64 + (16#64 + BitVec.ofNat 64 k)) ≠ s.sp + BitVec.ofNat 64 z at apart
      rw [addEq] at apart
      simpa [BitVec.add_assoc] using apart)
    rw [eq]
    exact image.save4
  have p4 : s4.pc = base + 24 := by rw [pc4, pc3, pc2, pc1, pc0, pc]; simp [BitVec.add_assoc]
  have e5 : ObservedStep (program base) s4 (observe (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) s4 s5) s5 := by
    apply ObservedStep.exec (by rw [st4]; exact running) ?_ rfl
    rw [p4]
    have eq := fetch_agrees s.mem s4.mem base (base + 24) (by
      intro k hk
      apply c4
      intro z hz
      have apart := separate (20 + k) (by omega) z hz
      have addEq : (4#64) + (20#64 + BitVec.ofNat 64 k) = 24#64 + BitVec.ofNat 64 k := by rw [← BitVec.add_assoc]; rfl
      simp only [BitVec.ofNat_add, BitVec.add_assoc] at apart
      change base + (4#64 + (20#64 + BitVec.ofNat 64 k)) ≠ s.sp + BitVec.ofNat 64 z at apart
      rw [addEq] at apart
      simpa [BitVec.add_assoc] using apart)
    rw [eq]
    exact image.save5
  have pc5 : s5.pc = s4.pc + 4 := h5.2.2.2.1
  have p5 : s5.pc = base + 28 := by rw [pc5, p4]; simp [BitVec.add_assoc]
  have e0Obs : observe (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s s0 = ⟨base + 4, base + 8, none⟩ := by
    change (⟨s.pc, s0.pc, none⟩ : Observation) = _
    rw [pc, p0]
  have e1Obs : observe (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) s0 s1 = ⟨base + 8, base + 12, some (.write (s.sp + 16))⟩ := by
    change (⟨s0.pc, s1.pc, some (.write (s0.sp + 16))⟩ : Observation) = _
    rw [p0, p1, sp0]
  have e2Obs : observe (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) s1 s2 = ⟨base + 12, base + 16, some (.write (s.sp + 32))⟩ := by
    change (⟨s1.pc, s2.pc, some (.write (s1.sp + 32))⟩ : Observation) = _
    rw [p1, p2, sp1]
  have e3Obs : observe (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) s2 s3 = ⟨base + 16, base + 20, some (.write (s.sp + 48))⟩ := by
    change (⟨s2.pc, s3.pc, some (.write (s2.sp + 48))⟩ : Observation) = _
    rw [p2, p3, sp2]
  have e4Obs : observe (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) s3 s4 = ⟨base + 20, base + 24, some (.write (s.sp + 64))⟩ := by
    change (⟨s3.pc, s4.pc, some (.write (s3.sp + 64))⟩ : Observation) = _
    rw [p3, p4, sp3]
  have e5Obs : observe (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) s4 s5 = ⟨base + 24, base + 28, some (.write (s.sp + 80))⟩ := by
    change (⟨s4.pc, s5.pc, some (.write (s4.sp + 80))⟩ : Observation) = _
    rw [p4, p5, sp4]
  exact ObservedReplay.step (e0Obs ▸ e0) (ObservedReplay.step (e1Obs ▸ e1) (ObservedReplay.step (e2Obs ▸ e2) (ObservedReplay.step (e3Obs ▸ e3) (ObservedReplay.step (e4Obs ▸ e4) (ObservedReplay.step (e5Obs ▸ e5) (ObservedReplay.done _))))))
theorem save_tail_steps (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base + 4) (image : SaveTailImage base s.mem)
    (separate : ∀ i < 24, ∀ j < 96, base + 4 + BitVec.ofNat 64 i ≠ s.sp + BitVec.ofNat 64 j) :
    Steps (program base) s (saveTail base s) :=
  observed_steps (save_tail_observed base s aligned grants running pc image separate)
end Quic.TlsHash.ARM64
