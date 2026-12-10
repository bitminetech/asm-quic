import Expected.QuicNonceARM64Baseline
import Proofs.QuicNonceContract
import Proofs.QuicNonceARM64

namespace Quic.Nonce.ARM64

open Arm64 Quic.Put24.Contract Registered

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s entry
    obtain ⟨t, replay, output, frame, abi⟩ := contract load.actualEntry s entry.core
    exact ⟨t, ⟨_, replay⟩, fun i => congrArg some (output i), frame,
      ⟨abi, abi.2.2.1.trans entry.link⟩, congrArg some abi.1⟩
  · intro load s t u rt ru
    obtain ⟨_, rt⟩ := rt
    obtain ⟨_, ru⟩ := ru
    exact congrArg Prod.fst (Option.some.inj (rt.symm.trans ru))
  · intro load s entry
    obtain ⟨t, replay, _⟩ := contract load.actualEntry s entry.core
    change (Quic.Vlen.ARM64.run (program load.actualEntry) 12 s).map Prod.snd = _
    rw [replay]
    apply congrArg some
    cases os <;> simp [expectedTrace, observations, Registered.trace, publicKey, OS.profile, entry.link]
  · intro load s entry
    apply Registered.footprint_from_extents
    · cases os <;> exact entry.core.codeExtent
    · exact entry.core.keysExtent
    · exact entry.core.numberExtent
    · exact entry.core.outputExtent
    · cases os <;> intro impossible <;> cases impossible

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Nonce.ARM64
