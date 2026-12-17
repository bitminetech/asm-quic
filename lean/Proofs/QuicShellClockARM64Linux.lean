import Proofs.QuicShellClockARM64Output

import Proofs.QuicShellTimeTotal

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model LinuxExpected)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def linuxPoints (p : Key) (s : State) :
    Clock.Points State where
  failed := Failed .linux p s
  first := FirstLinux p s
  second := SecondLinux p s
  filling := Filling .linux p s

theorem linuxFlow {l : Load .linuxArm} (e : Loaded .clock .linux l p s) :
    Clock.Flow (model .linux) p s (linuxPoints p s) := by
  refine ⟨monoLinux e,?_,?_,?_,?_,?_,?_⟩
  · intro now u h w cs ys post resume
    obtain ⟨t,convert,atTime,ptr,kept⟩ := nowOutput e now h
    exact convert.thenRun (wallLinux e now ⟨atTime,ptr⟩ kept w cs ys post resume)
  · intro now unix u h
    exact unixOutput e now unix h
  · intro now unix xs n u h len pos _ code bad
    exact failedReadLinux e now unix xs n u h len pos code bad
  · intro now unix xs n u h len pos _ bs progress fits _
    exact readLinux e now unix xs n u h len pos bs progress fits
  · intro now unix xs u h len
    exact ok_linux e now unix xs h len
  · intro u h
    exact fail_linux e h

theorem linuxTotal : (model .linux).Total := by
  apply Clock.Flow.total rfl
  intro l p s e
  exact ⟨(show Loaded .clock .linux l p s from e).geometry,linuxPoints p s,linuxFlow e⟩

theorem linux_equal : LinuxExpected := linuxTotal.equal

#print axioms linux_equal

end Quic.ShellTime.ARM64
