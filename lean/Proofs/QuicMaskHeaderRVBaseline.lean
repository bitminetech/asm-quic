import Expected.QuicMaskHeaderRVBaseline
import Proofs.QuicMaskHeaderContract
import Proofs.QuicMaskHeaderRISCV64Execution

noncomputable section

namespace Quic.MaskHeader.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

private theorem baseline : Baseline.Equal registered.Requirements := by
  apply equal_from_fetched
  · intro load s entry
    obtain ⟨t, steps, ram, ret, status, regs, _⟩ := contract s.context entry.core
    have schedule : fixedTrace s.context = Registered.trace .linuxRV (registered.publicKey load s) := by
      simp only [registered, ← entry.atEntry]
      rfl
    have stored : t.mem = registered.store s (registered.input s).word := by
      simpa only [registered, entry.initial] using ram
    refine ⟨⟨s.context, t⟩, ⟨rfl, ?_, by decide⟩, ⟨stored, ?_, ?_⟩,
      ⟨ret.trans (congrArg some entry.link), ?_⟩, status⟩
    · change (run sites.length).run s.machine = _
      rw [entry.initial, ← schedule]
      exact steps
    · intro a outside
      change t.mem[a]? = s.machine.mem[a]?
      rw [stored]
      exact patchWord_outside _ _ _ _ outside
    · intro i hi
      change t.mem[(s.context.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [stored]
      exact patchWord_byte _ _ _ _ hi
    · intro r preserved
      change t.regs.get? r = s.machine.regs.get? r
      rw [entry.initial]
      exact regs r preserved
  · intro load s left right a b first second
    have same := first.2.1.symm.trans second.2.1
    injection same with traces states
    refine ⟨Option.some.inj traces, ?_⟩
    have ctx := first.1.trans second.1.symm
    cases a
    cases b
    cases ctx
    cases states
    rfl
  · intro load s entry
    apply Registered.footprint_from_extent
    change (Baseline.Region.mk load.actualEntry 56).Valid
    rw [← entry.atEntry]
    exact entry.core.codeRegion

theorem linux_equal : LinuxExpected := baseline

end Quic.MaskHeader.RISCV64
