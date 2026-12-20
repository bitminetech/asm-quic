import Proofs.QuicSigalgsOkRISCV64Safety

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.SigalgsOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Quic.Baseline (Region)

private theorem readWord (t : Guest) (a v : Address)
    (atByte : ∀ j < 8, before t (address a j) = (v >>> (8*j)).setWidth 8) :
    word t a = v := by
  let mapping := {t.mapping with byteAt := before t}
  change mappedBytes mapping a 8 = _
  have zero : a = address a 0 := by simp [address]
  conv => lhs; arg 2; rw [zero]
  simp only [mappedBytes, mapping, addAddress]
  rw [atByte 0 (by decide), atByte 1 (by decide), atByte 2 (by decide),
    atByte 3 (by decide), atByte 4 (by decide), atByte 5 (by decide),
    atByte 6 (by decide), atByte 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp


theorem modelExec {l s} (h : Loaded l s) :
    ∃ t, registered.run l s (trace (key l s)) t ∧
      t.physicalAt = s.physicalAt ∧
      t.machine.regs.get? .x10 = some 0 ∧
      ProtectedFrame s.footprint s.machine t.machine ∧
      t.machine.mem = (patchWord s.machine (s.physicalAt s.output) (reference (key l s).bytes).2).mem ∧
      RetainsRegs s.machine t.machine := by
  obtain ⟨m, walk⟩ := checkedPath h
  refine ⟨{s with machine := m}, ⟨⟨m, rfl, walk.run, walk.ret⟩, ?_⟩, rfl,
    walk.status, walk.frame, walk.mem, walk.kept⟩
  intro e member eq
  have safe := safeTrace (key l s) h.geometry (sliceLength _ _ _) e member
  have fetch := safe.1
  have code := safe.2.1
  apply h.returnOutside
  rw [← eq]
  change l.actualEntry.toNat ≤ e.pc.toNat ∧ e.pc.toNat < l.actualEntry.toNat + 82
  change l.actualEntry.toNat ≤ e.pc.toNat ∧ e.pc.toNat + e.fetch ≤ l.actualEntry.toNat + 82 at code
  omega

private theorem result {l s t traceRun} (h : Loaded l s)
    (run : registered.run l s traceRun t) :
    traceRun = trace (key l s) ∧
    t.physicalAt = s.physicalAt ∧ t.footprint = s.footprint ∧
    t.machine.regs.get? .PC = some (callReturn l) ∧
    t.machine.regs.get? .x10 = some 0 ∧
    ProtectedFrame s.footprint s.machine t.machine ∧
    t.machine.mem = (patchWord s.machine (s.physicalAt s.output) (reference (key l s).bytes).2).mem := by
  obtain ⟨u, own, _, status, frame, mem, _⟩ := modelExec h
  obtain ⟨⟨tm, eq, exec, ret⟩, early⟩ := run
  obtain ⟨⟨um, eq', exec', ret'⟩, early'⟩ := own
  obtain ⟨rfl, rfl⟩ := Executes.unique exec exec' ret ret' early early'
  subst t
  subst u
  exact ⟨rfl, rfl, rfl, ret, status, frame, mem⟩

private theorem outputWord {l s t value} (h : Loaded l s)
    (physical : t.physicalAt = s.physicalAt)
    (mem : t.machine.mem = (patchWord s.machine (s.physicalAt s.output) value).mem) :
    word t s.output = value ∧
    (∀ a, ¬ (region s.output 8).Contains a → before t a = before s a) := by
  refine ⟨readWord t s.output value ?_, ?_⟩
  · intro j hj
    unfold before liveByte
    rw [physical, h.physicalOutput j hj, mem]
    rw [show address (s.physicalAt s.output) j = s.physicalAt s.output + BitVec.ofNat 64 j from rfl,
      patchWord_byte _ _ _ j hj]
    rfl
  · intro a outside
    unfold before liveByte
    rw [physical, mem, patchWord_outside]
    intro j hj eq
    apply h.outputNoSynonym a outside j hj
    exact BitVec.eq_of_toNat_eq eq

theorem linux_equal : LinuxExpected := by
  apply completed
  · intro l s events t h run
    have result := (result h run).2.2.2.2.1
    change (t.machine.regs.get? .x10).getD 0 = 0
    simp [result]
  · intro l s events t h run
    obtain ⟨_, physical, _, _, _, frame, mem⟩ := result h run
    obtain ⟨word, bytes⟩ := outputWord h physical mem
    exact ⟨word, bytes, frame⟩
  · intro l s events t h run e he
    rw [(result h run).1] at he
    obtain ⟨fetch, code, read, write, _⟩ := safeTrace _ h.geometry (sliceLength _ _ _) e he
    exact ⟨fetch, code, read, write⟩
  · intro l s events t h run
    obtain ⟨_, _, _, pc, _, frame, _⟩ := result h run
    exact ⟨pc, frame.1⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := modelExec h
      exact ⟨t, run⟩
    · intro l s events t h run
      have eventsEq := (result h run).1
      change events.length ≤ 28 + 9 * ((key l s).extent / 2)
      rw [eventsEq]
      exact traceBound _ (sliceLength _ _ _)
  · intro l s events t h run
    exact (result h run).1
  · intro l s events t h run
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [(result h run).1] at he
    have hp := (safeTrace _ h.geometry (sliceLength _ _ _) e he).2.2.2.2
    exact if_pos hp

end Quic.SigalgsOk.RISCV64
