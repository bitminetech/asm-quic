import Proofs.QuicShellClockX86Test

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model destination Reply)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def FirstLinux (p : Key) (s : Cpu) (now : Word) (t : Cpu) :=
  Active .linux p s t ∧ t.rip = plus p.entry 41 ∧
    ∃ sample : Timespec, t.mem.readSize .q (Clock.scratch .linuxX86 p) = sample.seconds ∧
      t.mem.readSize .q (Clock.scratch .linuxX86 p+8) = BitVec.ofNat 64 sample.nanos.val ∧ now = BitVec.ofNat 64 sample.micros

def SecondLinux (p : Key) (s : Cpu) (now unix : Word) (t : Cpu) :=
  Active .linux p s t ∧ t.rip = plus p.entry 95 ∧
    t.mem.readSize .q p.arg = now ∧ t.mem.readSize .q (Clock.scratch .linuxX86 p) = unix


theorem timeData {sample : Timespec} (r : Reply .linux p t .kernel (.time sample) u)
    (dst : destination .linux t .kernel = timeDst p) :
    u.mem.readSize .q (Clock.scratch .linuxX86 p) = sample.seconds ∧
    u.mem.readSize .q (Clock.scratch .linuxX86 p+8) = BitVec.ofNat 64 sample.nanos.val := by
  have out := r.written
  rw [dst] at out
  exact out

theorem timeKeep {l : Load .linuxX86} (e : Loaded .clock .linux l p s) {sample : Timespec} (r : Reply .linux p t .kernel (.time sample) u)
    (dst : destination .linux t .kernel = timeDst p) : u.mem.readSize .q p.arg = t.mem.readSize .q p.arg := by
  have room := (timeRoom e.geometry).1
  apply MemoryFrame.read64 (replyFrame r)
  intro i hi hit
  apply e.geometry.apart _ (Clock.inBuffer e.geometry (i := i) (by omega))
  rcases hit with a | a
  · exact a.2.1
  · have mem := Clock.touchedInside r.written a
    rw [dst] at mem
    exact ⟨Nat.le_trans room.1 mem.1,Nat.lt_of_lt_of_le mem.2 room.2⟩

theorem monoLinux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (sample : Monotonic .linux) :
    Clock.Block (model .linux) p s ⟨.monotonic,sample.answer⟩
      (Clock.beginPlan p .linuxX86 ++ Clock.monoPlan p .linuxX86 ++ Clock.monoTestPlan p .linuxX86)
      (Clock.check (model .linux) (Failed .linux p s) (FirstLinux p s) sample.read) := by
  intro cs ys post resume
  obtain ⟨u,init,su,pc,arg,_⟩ := setup_linux e
  have hu : Active .linux p s u := ⟨su,arg,fun ne => False.elim (ne rfl)⟩
  obtain ⟨t,query,act,loc,call,dst,mem⟩ := monoQuery e hu pc
  obtain ⟨early,gate⟩ := syscall31 e act loc
  have within : ∀ v, (destination .linux t .kernel).Contains v → transient .linux p v := by
    rw [dst];exact (timeRoom e.geometry).2.2
  refine (init.append query).thenRun (ys := .native (some ⟨plus p.entry 31,2,[]⟩) .kernel .monotonic ::
    (Clock.monoTestPlan p .linuxX86 ++ ys)) ?_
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

theorem wallLinux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (now : Word) (h : Active .linux p s u ∧ u.rip = plus p.entry 71)
    (kept : u.mem.readSize .q p.arg = now)
    (sample : Wall .linux) :
    Clock.Block (model .linux) p u ⟨.wall,sample.answer⟩
      ([cpu .clock .linuxX86 p 71 5 .none,cpu .clock .linuxX86 p 76 4 .none,cpu .clock .linuxX86 p 80 5 .none] ++ Clock.wallPlan p .linuxX86 ++ Clock.wallTestPlan p .linuxX86)
      (Clock.check (model .linux) (Failed .linux p s) (SecondLinux p s now) sample.read) := by
  intro cs ys post resume
  obtain ⟨t,query,act,loc,call,dst,mem⟩ := wallQuery e h.1 h.2
  obtain ⟨early,gate⟩ := syscall85 e act loc
  have within : ∀ v, (destination .linux t .kernel).Contains v → transient .linux p v := by
    rw [dst];exact (timeRoom e.geometry).2.2
  refine query.thenRun (ys := .native (some ⟨plus p.entry 85,2,[]⟩) .kernel .wall ::
    (Clock.wallTestPlan p .linuxX86 ++ ys)) ?_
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

end Quic.ShellTime.X86_64
