import Proofs.QuicShellClockARM64Return

import Proofs.QuicShellTimeTotal

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model WindowsExpected)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def winPoints (p : Key) (s : State) : Clock.Points State where
  failed := Failed .windows p s
  first := WinFirst p s
  second := WinSecond p s
  filling := Filling .windows p s

theorem winFlow {l : Load .windowsArm} (e : Loaded .clock .windows l p s) :
    Clock.Flow (model .windows) p s (winPoints p s) := by
  refine ⟨mono_windows e,?_,?_,entropy_windows_error e,entropy_windows_success e,?_,?_⟩
  · intro now u h w cs ys post resume
    exact wall_windows e now h.1 h.2.1 h.2.2 w cs ys post resume
  · intro now unix u h
    exact WinSecond.convert e now unix h
  · intro now unix xs u h len
    exact ok_windows e now unix xs h len
  · intro u h
    exact fail_windows e h

theorem winTotal : (model .windows).Total := by
  apply Clock.Flow.total rfl
  intro l p s e
  exact ⟨(show Loaded .clock .windows l p s from e).geometry,winPoints p s,winFlow e⟩

theorem windows_equal : WindowsExpected := winTotal.equal

#print axioms windows_equal

end Quic.ShellTime.ARM64
