import Expected.QuicVlenRVBaseline
import Proofs.QuicVlenContract
import Proofs.QuicVlenRISCV64

noncomputable section
namespace Quic.Vlen.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

private theorem trace_eq (load : Load .linuxRV) (s : State) (entry : LoadedEntry load s) :
    (expectedOffsets s.context).map (addr s.context) =
      pcTrace .linuxRV (registered.publicKey load s) := by
  let v := (value s.context).toNat
  by_cases h1 : v < 64
  · dsimp only [v] at h1
    simp [expectedOffsets, fuel, h1, addr, entry.atEntry, pcTrace, Registered.sites, registered, selectedWidth]
  · by_cases h2 : v < 16384
    · dsimp only [v] at h1 h2
      simp [expectedOffsets, fuel, h1, h2, addr, entry.atEntry, pcTrace, Registered.sites, registered, selectedWidth]
    · by_cases h3 : v < 1073741824 <;> dsimp only [v] at h1 h2 h3 <;>
        simp [expectedOffsets, fuel, h1, h2, h3, addr, entry.atEntry, pcTrace, Registered.sites,
          registered, selectedWidth]

theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched
  · intro load s entry
    obtain ⟨t, replay, effect⟩ := execution s.context entry.core
    refine ⟨⟨s.context, t⟩, ⟨rfl, ?_⟩, ⟨?_, ?_⟩,
      ⟨effect.2.2.1.trans (congrArg some entry.link), ?_⟩, effect.2.1⟩
    · rw [← trace_eq load s entry, entry.initial]
      exact replay
    · change t.mem = (patchWord s.machine s.context.physical (registered.word entry)).mem
      rw [entry.initial]
      exact effect.1
    · intro i hi
      change t.mem[(s.context.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [effect.1]
      exact patchWord_byte _ _ _ i hi
    · intro r pc next status data const
      rw [entry.initial]
      exact effect.2.2.2 r pc next status data const
  · intro load s left right a b first second
    have state := (EStateM.Result.ok.inj (first.2.symm.trans second.2)).2
    have context : a.context = b.context := first.1.trans second.1.symm
    cases a
    cases b
    cases context
    cases state
    rfl
  · intro load s pcs t entry fetched
    obtain ⟨_, replay, _⟩ := execution s.context entry.core
    have step := fetched.2
    rw [entry.initial] at step
    exact (Option.some.inj (EStateM.Result.ok.inj (step.symm.trans replay)).1).trans
      (trace_eq load s entry)
  · intro _ _
    rfl
  · intro load s entry
    apply footprint_from_extent
    · change (Baseline.Region.mk load.actualEntry 48).Valid
      rw [← entry.atEntry]
      exact entry.core.codeRegion
    · exact selected_cases _

end Quic.Vlen.RISCV64
