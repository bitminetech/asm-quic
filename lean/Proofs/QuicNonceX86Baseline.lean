import Expected.QuicNonceX86Baseline
import Proofs.QuicNonceContract
import Proofs.QuicNonceX86_64

namespace Quic.Nonce.X86_64

open X86 Quic.Put24.Contract Registered

private theorem baseline (os : OS) : Baseline.Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    obtain ⟨status, stack, ret, live, saved, controls⟩ := call_abi _ _ _ _ _ entry.core
    exact ⟨call s, fetched _ _ _ _ _ entry.core, fun i => congrArg some (result _ _ _ _ _ entry.core i),
      frame _ _ _ _ _ entry.core, ⟨ret.trans entry.link, stack, live, saved, controls⟩, congrArg some status⟩
  · intro load s t u rt ru
    exact Option.some.inj (rt.symm.trans ru)
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    change modeledTrace s = _
    rw [Quic.Nonce.X86_64.trace _ _ _ _ _ entry.core]
    cases os <;> simp [expectedTrace, Registered.trace, publicKey, OS.profile]
  · intro load s admitted
    obtain ⟨entry⟩ := admitted
    apply Registered.footprint_from_extents
    · cases os <;> exact entry.core.codeExtent
    · exact entry.core.keysExtent
    · exact entry.core.numberExtent
    · exact entry.core.outputExtent
    · intro _
      exact entry.core.stackExtent

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Nonce.X86_64
