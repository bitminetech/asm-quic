import Proofs.QuicShellClockARM64Scale

import Proofs.QuicShellTimeTotal

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model MacosExpected)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def macPoints (p : Key) (s : State) : Clock.Points State where
  failed := Failed .macos p s
  first := MacFirst p s
  second := MacSecond p s
  filling := Filling .macos p s

theorem macFlow {l : Load .macosArm} (e : Loaded .clock .macos l p s) :
    Clock.Flow (model .macos) p s (macPoints p s) := by
  refine ⟨mono_macos e,?_,?_,entropy_macos_error e,entropy_macos_success e,?_,?_⟩
  · intro now u h w cs ys post resume
    obtain ⟨t,convert,atTime,ptr,kept⟩ := MacFirst.convert e now h
    exact convert.thenRun (wall_macos e now atTime ptr kept w cs ys post resume)
  · intro now unix u h
    exact MacSecond.convert e now unix h
  · intro now unix xs u h len
    exact ok_macos e now unix xs h len
  · intro u h
    exact fail_macos e h

theorem macTotal : (model .macos).Total := by
  apply Clock.Flow.total rfl
  intro l p s e
  exact ⟨(show Loaded .clock .macos l p s from e).geometry,macPoints p s,macFlow e⟩

theorem macos_equal : MacosExpected := macTotal.equal

#print axioms macos_equal

end Quic.ShellTime.ARM64
