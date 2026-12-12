import Proofs.QuicAppPendingX86_64Paired

namespace Quic.AppPending.X86_64

open Quic.Expected.AppPending.Baseline
open Quic.Expected.AppPending.X86_64

theorem registered_equal (os : OS) : Quic.Baseline.Equal (requirements (registered os)) := by
  apply Quic.AppPending.Baseline.assemble
  · intro l args slots s e
    obtain ⟨_, es, t, _, run, _⟩ := registered_execution e
    exact ⟨es, t, run⟩
  · intro l args slots s es t e run
    exact registered_outcome e run
  · intro l args slots s es t e run
    obtain ⟨_, _, _, path, _, _, abi, _⟩ := registered_execution e
    obtain ⟨trace, exec, _, safe⟩ := registered_scope e path abi.1 abi.2.1
    obtain ⟨rfl, rfl⟩ := uniqueExecution run exec
    exact safe
  · exact registered_independence os
  · exact registered_trace os

theorem linux_equal : LinuxExpected := registered_equal .linux

theorem macos_equal : MacosExpected := registered_equal .macos

theorem windows_equal : WindowsExpected := registered_equal .windows

end Quic.AppPending.X86_64
