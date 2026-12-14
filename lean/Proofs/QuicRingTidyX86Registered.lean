import Proofs.QuicRingTidyScope
import Expected.QuicRingTidyX86Registered
import Proofs.QuicRingTidyX86Bytes
import Proofs.QuicRingTidyX86Lease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline

private theorem x86Timing : X86Timing := by
  intro base left right retire cost a b eq
  obtain ⟨ev, t, u, leftSteps, rightSteps, leftPC, rightPC, _⟩ :=
    X86_64.trace_noninterference base left right a b eq
  exact ⟨ev, ev, t, u, leftSteps, rightSteps, leftPC, rightPC, rfl⟩

private theorem x86Equal (os : X86OS) (linked : X86_64.TightLinkedExecutionExpected os.profile) :
    Equal (requirements (x86 os)) :=
  assemble (x86 os) linked X86_64.byte_correspondence X86_64.observed_data_lease
    X86_64.trace_noninterference portable_disclosure x86Timing
    (show (X86_64.encoding.map Prod.snd).all ordinaryX86 = true by decide +kernel)

theorem linuxX86_equal : LinuxX86Expected := x86Equal .linux X86_64.linux_tight_execution
theorem windowsX86_equal : WindowsX86Expected := x86Equal .windows X86_64.windows_tight_execution
theorem macosX86_equal : MacosX86Expected := x86Equal .macos X86_64.macos_tight_execution

end Quic.RingTidy.Registered
