import Proofs.QuicTlsHashARM64SaveReplay
namespace Quic.TlsHash.ARM64
open Arm64
set_option maxRecDepth 4000
theorem save_prologue_observed (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base) (image : SaveImage base s.mem)
    (separate : ∀ i < 28, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j) :
    ObservedReplay (program base) s (saveTrace base s.sp) (savePrologue base s) := by
  have left : s.mem.canWrite (s.sp - 96) 8 = true := by simpa using grants 0 (by decide)
  have right : s.mem.canWrite (s.sp - 96 + 8) 8 = true := by simpa using grants 1 (by decide)
  let first := (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s
  have h := save_link_first base s aligned left right
  change first.sp = _ ∧ first.mem.read64 (first.sp + 8) = _ ∧ first.readReg64 .x0 = _ ∧
    first.status = _ ∧ first.pc = _ at h
  obtain ⟨sp, _, _, st, next⟩ := h
  have g := save_first_grants base s aligned left right
  change ∀ p n, first.mem.canWrite p n = s.mem.canWrite p n at g
  have falign : first.spAligned = true := by simpa [State.spAligned, State.writeReg64, sp] using frameAligned
  have fg : ∀ n : Nat, n < 12 → first.mem.canWrite (first.sp + BitVec.ofNat 64 (8*n)) 8 = true := by
    intro n hn
    rw [g, sp]
    exact grants n hn
  have cells (q : BitVec 64) (out : ∀ i < 96, q ≠ s.sp - 96 + BitVec.ofNat 64 i) :
      first.mem.cells q = s.mem.cells q := by
    apply save_first_outside base s q aligned left right
    · intro i hi; exact out i (by omega)
    · intro i hi; simpa [BitVec.ofNat_add, BitVec.add_assoc] using out (8 + i) (by omega)
  have fetch (off : Nat) (bounded : 4 ≤ off ∧ off + 4 ≤ 28) :
      (program base).fetchMem first.mem (base + BitVec.ofNat 64 off) =
      (program base).fetchMem s.mem (base + BitVec.ofNat 64 off) := by
    apply fetch_agrees
    intro i hi
    apply cells
    intro j hj
    have apart := separate (off + i) (by omega) j hj
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using apart
  have tailImage : SaveTailImage base first.mem := by
    constructor
    · simpa using (fetch 4 (by omega)).trans (by simpa using image.tail.fp)
    · simpa using (fetch 8 (by omega)).trans (by simpa using image.tail.save1)
    · simpa using (fetch 12 (by omega)).trans (by simpa using image.tail.save2)
    · simpa using (fetch 16 (by omega)).trans (by simpa using image.tail.save3)
    · simpa using (fetch 20 (by omega)).trans (by simpa using image.tail.save4)
    · simpa using (fetch 24 (by omega)).trans (by simpa using image.tail.save5)
  have apart : ∀ i < 24, ∀ j < 96, base + 4 + BitVec.ofNat 64 i ≠ first.sp + BitVec.ofNat 64 j := by
    intro i hi j hj
    have h := separate (4 + i) (by omega) j hj
    simpa [sp, BitVec.ofNat_add, BitVec.add_assoc] using h
  have beginStep : ObservedStep (program base) s
      (observe (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s first) first := by
    apply ObservedStep.exec running ?_ rfl
    rw [pc]
    exact image.first
  have rest := save_tail_observed base first falign fg (by rw [st]; exact running)
    (by rw [next, pc]) tailImage apart
  have firstObs : observe (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s first =
      ⟨base, base + 4, some (.write (s.sp - 96))⟩ := by
    change (⟨s.pc, first.pc, some (.write (s.sp + (-96#64)))⟩ : Observation) = _
    rw [next, pc, BitVec.sub_eq_add_neg]
    rfl
  rw [sp] at rest
  exact .step (firstObs ▸ beginStep) rest
theorem save_prologue_steps (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base) (image : SaveImage base s.mem)
    (separate : ∀ i < 28, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j) :
    Steps (program base) s (savePrologue base s) :=
  observed_steps (save_prologue_observed base s aligned frameAligned grants running pc image separate)
end Quic.TlsHash.ARM64
