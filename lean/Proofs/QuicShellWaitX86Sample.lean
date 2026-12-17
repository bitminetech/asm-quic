import Proofs.QuicShellWaitX86Test



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def FirstLinux (p : Key) (s : Cpu) (w : Resources) (sample : Monotonic .linux) (t : Cpu) :=
  Armed .linux p s w t ∧ t.rip = plus p.entry 46 ∧
    ∃ ts : Timespec, t.mem.readSize .q (Wait.scratch .linuxX86 p) = ts.seconds ∧
      t.mem.readSize .q ((Wait.scratch .linuxX86 p)+8) = BitVec.ofNat 64 ts.nanos.val ∧
      sample.read = some (BitVec.ofNat 64 ts.micros)

theorem monoLinux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) (sample : Monotonic .linux) :
    Wait.Block (model .linux) p s ⟨.monotonic,sample.answer⟩
      (Wait.beginPlan p .linuxX86 ++ Wait.monoPlan p .linuxX86 ++ Wait.monoTestPlan p .linuxX86)
      (fun t => if sample.read.isSome then FirstLinux p s w sample t
        else Stable .linux p s t ∧ t.rip = plus p.entry 191) := by
  intro cs ys post resume
  obtain ⟨u,init,hu,pc⟩ := arm_linux e input
  obtain ⟨t,query,act,loc,call,dst,empty,ptr⟩ := monoQuery e hu pc
  obtain ⟨early,gate⟩ := syscall35 e act.toStable loc
  have within : ∀ v, Wait.touched .linuxX86 .kernel (args .linux t) v → transient .linux p v := by
    intro v hit
    change (array .linux t .kernel).Contains v ∨ (interval .linux t).Contains v at hit
    rw [dst,empty] at hit
    exact hit.elim ((timeRoom e.geometry).2.2 v) (fun h => False.elim (Nat.not_lt_zero _ h.2))
  refine (init.append query).thenRun (ys := .native (some ⟨plus p.entry 35,2,[]⟩) .kernel .monotonic ::
    (Wait.monoTestPlan p .linuxX86 ++ ys)) ?_
  cases sample with
  | linux ts bound =>
    refine .invoke early gate call.ready
      (timePossible t ts (by rw [dst];exact (timeRoom e.geometry).2.1) (by rw [dst,ptr];rfl)) ?_
    intro v r
    change Reply .linux p t .kernel (.time ts) v at r
    obtain ⟨after,atPC⟩ := call.after e.geometry r within
    obtain ⟨z,check,hz,pcz,same,_⟩ := skip_linux e after atPC r.result
    have data := r.written
    unfold Wait.Written at data
    rw [ptr] at data
    apply check.thenRun
    apply resume z
    exact show FirstLinux p s w (.linux ts bound) z from
      ⟨hz,pcz,ts,by rw [same];exact data.1,by rw [same];exact data.2,rfl⟩
  | error code err =>
    refine .invoke early gate call.ready (failedPossible t .kernel code) ?_
    intro v r
    change Reply .linux p t .kernel (.failure code) v at r
    obtain ⟨after,atPC⟩ := call.after e.geometry r within
    have nz : code ≠ 0#64 := by intro h;subst code;contradiction
    obtain ⟨z,check,hz,pcz,_,_⟩ := take_linux e after atPC (fun h => nz (Eq.trans (Eq.symm r.result) h))
    exact check.thenRun (resume z (show Stable .linux p s z ∧ z.rip = plus p.entry 191 from ⟨hz.toStable,pcz⟩))

end Quic.ShellTime.X86_64.WaitProof
