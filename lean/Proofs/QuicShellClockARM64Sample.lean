import Proofs.QuicShellClockARM64Test

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model destination Reply)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def FirstLinux (p : Key) (s : State) (now : Word) (t : State) :=
  Active .linux p s t ∧ t.pc = plus p.entry 56 ∧
    ∃ sample : Timespec, t.mem.read64 (Clock.scratch .linuxArm p) = sample.seconds ∧
      t.mem.read64 (Clock.scratch .linuxArm p+8) = BitVec.ofNat 64 sample.nanos.val ∧ now = BitVec.ofNat 64 sample.micros

def SecondLinux (p : Key) (s : State) (now unix : Word) (t : State) :=
  Active .linux p s t ∧ t.pc = plus p.entry 112 ∧
    t.mem.read64 p.arg = now ∧ t.mem.read64 (Clock.scratch .linuxArm p) = unix


theorem timeData {sample : Timespec} (r : Reply .linux p t .kernel (.time sample) u)
    (dst : destination .linux t .kernel = timeDst p) :
    u.mem.read64 (Clock.scratch .linuxArm p) = sample.seconds ∧
    u.mem.read64 (Clock.scratch .linuxArm p+8) = BitVec.ofNat 64 sample.nanos.val := by
  have out := r.written
  rw [dst] at out
  exact out

theorem timeKeep {l : Load .linuxArm} (e : Loaded .clock .linux l p s) {sample : Timespec} (r : Reply .linux p t .kernel (.time sample) u)
    (dst : destination .linux t .kernel = timeDst p) : u.mem.read64 p.arg = t.mem.read64 p.arg := by
  have room := (timeRoom e.geometry).1
  apply MemoryFrame.read64 (replyFrame r)
  intro i hi hit
  apply e.geometry.apart _ (Clock.inBuffer e.geometry (i := i) (by omega))
  rcases hit with a | a
  · exact a.2.1
  · have mem := Clock.touchedInside r.written a
    rw [dst] at mem
    exact ⟨Nat.le_trans room.1 mem.1,Nat.lt_of_lt_of_le mem.2 room.2⟩

theorem monoLinux {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (sample : Monotonic .linux) :
    Clock.Block (model .linux) p s ⟨.monotonic,sample.answer⟩
      (Clock.beginPlan p .linuxArm ++ Clock.monoPlan p .linuxArm ++ Clock.monoTestPlan p .linuxArm)
      (Clock.check (model .linux) (Failed .linux p s) (FirstLinux p s) sample.read) := by
  intro cs ys post resume
  obtain ⟨u,init,su,pc,arg,_⟩ := setup_linux e
  have hu : Active .linux p s u := ⟨su,arg,fun ne => False.elim (ne rfl)⟩
  obtain ⟨t,query,act,loc,call,dst,mem⟩ := monoQuery e hu pc
  obtain ⟨early,gate⟩ := syscall44 e act loc
  have within : ∀ v, (destination .linux t .kernel).Contains v → transient .linux p v := by
    rw [dst];exact (timeRoom e.geometry).2.2
  refine (init.append query).thenRun (ys := .native (some ⟨plus p.entry 44,4,[]⟩) .kernel .monotonic ::
    (Clock.monoTestPlan p .linuxArm ++ ys)) ?_
  cases sample with
  | linux ts bound =>
    refine .invoke early gate call.ready (timePossible t ts (by rw [dst];exact (timeRoom e.geometry).2.1) (by rw [dst];rfl)) ?_
    intro v r
    change Reply .linux p t .kernel (.time ts) v at r
    obtain ⟨after,atPC⟩ := call.after e.geometry r within
    obtain ⟨z,check,hz,pcz,same⟩ := monoOK e after atPC r.result
    obtain ⟨secs,nanos⟩ := timeData r dst
    apply check.thenRun
    apply resume z
    exact ⟨hz,pcz,ts,by rw [same];exact secs,by rw [same];exact nanos,rfl⟩
  | error code err =>
    refine .invoke early gate call.ready (failedPossible t .kernel code) ?_
    intro v r
    change Reply .linux p t .kernel (.failure code) v at r
    obtain ⟨after,atPC⟩ := call.after e.geometry r within
    obtain ⟨z,check,hz,pcz,same⟩ := monoFailed e after atPC code r.result err
    exact check.thenRun (resume z ⟨hz,pcz⟩)

theorem wallLinux {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (now : Word) (h : Active .linux p s u ∧ u.pc = plus p.entry 88)
    (kept : u.mem.read64 p.arg = now)
    (sample : Wall .linux) :
    Clock.Block (model .linux) p u ⟨.wall,sample.answer⟩
      ([cpu .clock .linuxArm p 88 4 .none,cpu .clock .linuxArm p 92 4 .none,cpu .clock .linuxArm p 96 4 .none] ++ Clock.wallPlan p .linuxArm ++ Clock.wallTestPlan p .linuxArm)
      (Clock.check (model .linux) (Failed .linux p s) (SecondLinux p s now) sample.read) := by
  intro cs ys post resume
  obtain ⟨t,query,act,loc,call,dst,mem⟩ := wallQuery e h.1 h.2
  obtain ⟨early,gate⟩ := syscall100 e act loc
  have within : ∀ v, (destination .linux t .kernel).Contains v → transient .linux p v := by
    rw [dst];exact (timeRoom e.geometry).2.2
  refine query.thenRun (ys := .native (some ⟨plus p.entry 100,4,[]⟩) .kernel .wall ::
    (Clock.wallTestPlan p .linuxArm ++ ys)) ?_
  cases sample with
  | linux ts bound =>
    refine .invoke early gate call.ready (timePossible t ts (by rw [dst];exact (timeRoom e.geometry).2.1) (by rw [dst];rfl)) ?_
    intro v r
    change Reply .linux p t .kernel (.time ts) v at r
    obtain ⟨after,atPC⟩ := call.after e.geometry r within
    obtain ⟨z,check,hz,pcz,same⟩ := wallOK e after atPC r.result
    obtain ⟨secs,nanos⟩ := timeData r dst
    apply check.thenRun
    apply resume z
    refine ⟨hz,pcz,?_,?_⟩
    · rw [same,timeKeep e r dst,mem];exact kept
    · rw [same];exact secs
  | error code err =>
    refine .invoke early gate call.ready (failedPossible t .kernel code) ?_
    intro v r
    change Reply .linux p t .kernel (.failure code) v at r
    obtain ⟨after,atPC⟩ := call.after e.geometry r within
    obtain ⟨z,check,hz,pcz,same⟩ := wallFailed e after atPC code r.result err
    exact check.thenRun (resume z ⟨hz,pcz⟩)

end Quic.ShellTime.ARM64
