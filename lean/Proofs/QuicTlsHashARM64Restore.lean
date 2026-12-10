import Proofs.QuicTlsHashARM64Observed
import Proofs.QuicTlsHashARM64Frame
namespace Quic.TlsHash.ARM64
open Arm64
theorem restore_observed (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base + 40) (image : RestoreImage base s.mem) :
    ObservedReplay (program base) s (restoreTrace base s.sp (restoreFull base s).pc) (restoreFull base s) := by
  let s1 := restoreOne base s 80 (.gpr 27) (.gpr 28)
  have l1 : s.mem.canRead (s.sp + 80) 8 = true := by simpa [BitVec.add_assoc] using grants 10 (by decide)
  have r1 : s.mem.canRead (s.sp + 80 + 8) 8 = true := by simpa [BitVec.add_assoc] using grants 11 (by decide)
  have h1 := restore_step_summary base s 80 (.gpr 27) (.gpr 28) (by simp [savedPair]) aligned l1 r1
  change s1.readReg64 .x0 = s.readReg64 .x0 ∧ s1.mem = s.mem ∧ s1.sp = s.sp ∧ s1.status = s.status ∧ s1.pc = s.pc + 4 at h1
  obtain ⟨x1, m1, sp1, st1, pc1⟩ := h1
  let s2 := restoreOne base s1 64 (.gpr 25) (.gpr 26)
  have a2 : s1.spAligned = true := by simpa [State.spAligned, sp1] using aligned
  have l2 : s1.mem.canRead (s1.sp + 64) 8 = true := by simpa [BitVec.add_assoc, m1, sp1] using grants 8 (by decide)
  have r2 : s1.mem.canRead (s1.sp + 64 + 8) 8 = true := by simpa [BitVec.add_assoc, m1, sp1] using grants 9 (by decide)
  have h2 := restore_step_summary base s1 64 (.gpr 25) (.gpr 26) (by simp [savedPair]) a2 l2 r2
  change s2.readReg64 .x0 = s1.readReg64 .x0 ∧ s2.mem = s1.mem ∧ s2.sp = s1.sp ∧ s2.status = s1.status ∧ s2.pc = s1.pc + 4 at h2
  obtain ⟨x2, m2, sp2, st2, pc2⟩ := h2
  have m2 : s2.mem = s.mem := m2.trans m1
  have sp2 : s2.sp = s.sp := sp2.trans sp1
  have st2 : s2.status = s.status := st2.trans st1
  have x2 : s2.readReg64 .x0 = s.readReg64 .x0 := x2.trans x1
  let s3 := restoreOne base s2 48 (.gpr 23) (.gpr 24)
  have a3 : s2.spAligned = true := by simpa [State.spAligned, sp2] using aligned
  have l3 : s2.mem.canRead (s2.sp + 48) 8 = true := by simpa [BitVec.add_assoc, m2, sp2] using grants 6 (by decide)
  have r3 : s2.mem.canRead (s2.sp + 48 + 8) 8 = true := by simpa [BitVec.add_assoc, m2, sp2] using grants 7 (by decide)
  have h3 := restore_step_summary base s2 48 (.gpr 23) (.gpr 24) (by simp [savedPair]) a3 l3 r3
  change s3.readReg64 .x0 = s2.readReg64 .x0 ∧ s3.mem = s2.mem ∧ s3.sp = s2.sp ∧ s3.status = s2.status ∧ s3.pc = s2.pc + 4 at h3
  obtain ⟨x3, m3, sp3, st3, pc3⟩ := h3
  have m3 : s3.mem = s.mem := m3.trans m2
  have sp3 : s3.sp = s.sp := sp3.trans sp2
  have st3 : s3.status = s.status := st3.trans st2
  have x3 : s3.readReg64 .x0 = s.readReg64 .x0 := x3.trans x2
  let s4 := restoreOne base s3 32 (.gpr 21) (.gpr 22)
  have a4 : s3.spAligned = true := by simpa [State.spAligned, sp3] using aligned
  have l4 : s3.mem.canRead (s3.sp + 32) 8 = true := by simpa [BitVec.add_assoc, m3, sp3] using grants 4 (by decide)
  have r4 : s3.mem.canRead (s3.sp + 32 + 8) 8 = true := by simpa [BitVec.add_assoc, m3, sp3] using grants 5 (by decide)
  have h4 := restore_step_summary base s3 32 (.gpr 21) (.gpr 22) (by simp [savedPair]) a4 l4 r4
  change s4.readReg64 .x0 = s3.readReg64 .x0 ∧ s4.mem = s3.mem ∧ s4.sp = s3.sp ∧ s4.status = s3.status ∧ s4.pc = s3.pc + 4 at h4
  obtain ⟨x4, m4, sp4, st4, pc4⟩ := h4
  have m4 : s4.mem = s.mem := m4.trans m3
  have sp4 : s4.sp = s.sp := sp4.trans sp3
  have st4 : s4.status = s.status := st4.trans st3
  have x4 : s4.readReg64 .x0 = s.readReg64 .x0 := x4.trans x3
  let s5 := restoreOne base s4 16 (.gpr 19) (.gpr 20)
  have a5 : s4.spAligned = true := by simpa [State.spAligned, sp4] using aligned
  have l5 : s4.mem.canRead (s4.sp + 16) 8 = true := by simpa [BitVec.add_assoc, m4, sp4] using grants 2 (by decide)
  have r5 : s4.mem.canRead (s4.sp + 16 + 8) 8 = true := by simpa [BitVec.add_assoc, m4, sp4] using grants 3 (by decide)
  have h5 := restore_step_summary base s4 16 (.gpr 19) (.gpr 20) (by simp [savedPair]) a5 l5 r5
  change s5.readReg64 .x0 = s4.readReg64 .x0 ∧ s5.mem = s4.mem ∧ s5.sp = s4.sp ∧ s5.status = s4.status ∧ s5.pc = s4.pc + 4 at h5
  obtain ⟨_, m5, sp5, st5, pc5⟩ := h5
  have m5 : s5.mem = s.mem := m5.trans m4
  have sp5 : s5.sp = s.sp := sp5.trans sp4
  have st5 : s5.status = s.status := st5.trans st4
  have e1 : ObservedStep (program base) s (observe (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s s1) s1 := by
    apply ObservedStep.exec running ?_ rfl
    rw [pc]
    exact image.fetch1
  have e2 : ObservedStep (program base) s1 (observe (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s1 s2) s2 := by
    apply ObservedStep.exec (by rw [st1]; exact running) ?_ rfl
    have p1 : s1.pc = base + 44 := by rw [pc1, pc]; simp [BitVec.add_assoc]
    rw [m1, p1]
    exact image.fetch2
  have e3 : ObservedStep (program base) s2 (observe (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s2 s3) s3 := by
    apply ObservedStep.exec (by rw [st2]; exact running) ?_ rfl
    have p2 : s2.pc = base + 48 := by rw [pc2, pc1, pc]; simp [BitVec.add_assoc]
    rw [m2, p2]
    exact image.fetch3
  have e4 : ObservedStep (program base) s3 (observe (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s3 s4) s4 := by
    apply ObservedStep.exec (by rw [st3]; exact running) ?_ rfl
    have p3 : s3.pc = base + 52 := by rw [pc3, pc2, pc1, pc]; simp [BitVec.add_assoc]
    rw [m3, p3]
    exact image.fetch4
  have e5 : ObservedStep (program base) s4 (observe (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s4 s5) s5 := by
    apply ObservedStep.exec (by rw [st4]; exact running) ?_ rfl
    have p4 : s4.pc = base + 56 := by rw [pc4, pc3, pc2, pc1, pc]; simp [BitVec.add_assoc]
    rw [m4, p4]
    exact image.fetch5
  have align : s5.spAligned = true := by simpa [State.spAligned, sp5] using aligned
  have left : s5.mem.canRead s5.sp 8 = true := by simpa [m5, sp5] using grants 0 (by decide)
  have right : s5.mem.canRead (s5.sp + 8) 8 = true := by simpa [m5, sp5] using grants 1 (by decide)
  let v := (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s5
  have h := last_pair_keeps base s5 align left right
  change v.readReg64 .x0 = _ ∧ v.mem = _ ∧ v.sp = _ ∧ v.status = _ ∧ v.pc = _ ∧ _ at h
  obtain ⟨_, vm, _, vt, vp, _, _⟩ := h
  have p5 : s5.pc = base + 60 := by rw [pc5, pc4, pc3, pc2, pc1, pc]; simp [BitVec.add_assoc]
  have e6 : ObservedStep (program base) s5 (observe (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s5 v) v := by
    apply ObservedStep.exec (by rw [st5]; exact running) ?_ rfl
    rw [m5, p5]
    exact image.finalPair
  have p6 : v.pc = base + 64 := by rw [vp, p5]; simp [BitVec.add_assoc]
  have e7 : ObservedStep (program base) v (observe (.ret .lr) v (restoreFull base s)) (restoreFull base s) := by
    apply ObservedStep.exec (by rw [vt, st5]; exact running) ?_ rfl
    rw [vm, m5, p6]
    exact image.ret
  have p1 : s1.pc = base + 44 := by rw [pc1, pc]; simp [BitVec.add_assoc]
  have p2 : s2.pc = base + 48 := by rw [pc2, pc1, pc]; simp [BitVec.add_assoc]
  have p3 : s3.pc = base + 52 := by rw [pc3, pc2, pc1, pc]; simp [BitVec.add_assoc]
  have p4 : s4.pc = base + 56 := by rw [pc4, pc3, pc2, pc1, pc]; simp [BitVec.add_assoc]
  have e1Obs : observe (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s s1 = ⟨base + 40, base + 44, some (.read (s.sp + 80))⟩ := by
    change (⟨s.pc, s1.pc, some (.read (s.sp + 80))⟩ : Observation) = _
    rw [pc, p1]
  have e2Obs : observe (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) s1 s2 = ⟨base + 44, base + 48, some (.read (s.sp + 64))⟩ := by
    change (⟨s1.pc, s2.pc, some (.read (s1.sp + 64))⟩ : Observation) = _
    rw [p1, p2, sp1]
  have e3Obs : observe (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) s2 s3 = ⟨base + 48, base + 52, some (.read (s.sp + 48))⟩ := by
    change (⟨s2.pc, s3.pc, some (.read (s2.sp + 48))⟩ : Observation) = _
    rw [p2, p3, sp2]
  have e4Obs : observe (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) s3 s4 = ⟨base + 52, base + 56, some (.read (s.sp + 32))⟩ := by
    change (⟨s3.pc, s4.pc, some (.read (s3.sp + 32))⟩ : Observation) = _
    rw [p3, p4, sp3]
  have e5Obs : observe (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) s4 s5 = ⟨base + 56, base + 60, some (.read (s.sp + 16))⟩ := by
    change (⟨s4.pc, s5.pc, some (.read (s4.sp + 16))⟩ : Observation) = _
    rw [p4, p5, sp4]
  have e6Obs : observe (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s5 v = ⟨base + 60, base + 64, some (.read s.sp)⟩ := by
    change (⟨s5.pc, v.pc, some (.read s5.sp)⟩ : Observation) = _
    rw [p5, p6, sp5]
  have e7Obs : observe (.ret .lr) v (restoreFull base s) = ⟨base + 64, (restoreFull base s).pc, none⟩ := by
    change (⟨v.pc, (restoreFull base s).pc, none⟩ : Observation) = _
    rw [p6]
  exact ObservedReplay.step (e1Obs ▸ e1) (ObservedReplay.step (e2Obs ▸ e2) (ObservedReplay.step (e3Obs ▸ e3) (ObservedReplay.step (e4Obs ▸ e4) (ObservedReplay.step (e5Obs ▸ e5) (ObservedReplay.step (e6Obs ▸ e6) (ObservedReplay.step (e7Obs ▸ e7) (ObservedReplay.done _)))))))
theorem restore_steps (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base + 40) (image : RestoreImage base s.mem) :
    Steps (program base) s (restoreFull base s) :=
  observed_steps (restore_observed base s aligned grants running pc image)
end Quic.TlsHash.ARM64
