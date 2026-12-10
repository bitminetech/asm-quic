import Expected.QuicNonceRVBaseline
import Proofs.QuicNonceContract
import Proofs.QuicNonceRISCV64

noncomputable section

namespace Quic.Nonce.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.Put24.Contract Registered

theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched
  · intro load c entry
    obtain ⟨t, fetched, status, ret, preserve, output, frame, _⟩ := runContract c
    exact ⟨t, fetched, output, frame, ⟨ret.trans (congrArg some entry.link), preserve⟩, status⟩
  · intro load c t u rt ru
    exact (EStateM.Result.ok.inj (rt.symm.trans ru)).2
  · intro load c entry
    obtain ⟨_, _, _, _, _, _, _, observations⟩ := runContract c
    refine ⟨by decide +kernel, observations, observations.1.trans ?_⟩
    rw [entry.atEntry]
    rfl
  · intro load c entry
    apply Registered.footprint_from_extents
    · change (Baseline.Region.mk load.actualEntry 60).Valid
      rw [← entry.atEntry]
      exact entry.executableExtent
    · exact c.keysExtent
    · exact c.numberExtent
    · exact c.outputExtent
    · intro impossible
      cases impossible

end Quic.Nonce.RISCV64
