import Proofs.QuicShellClockARM64Call

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem counterReturn {l cl : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (bind : CounterImage .arm .clock p cl s.mem.read8)
    (entry : ShellNow.ARM64.Loaded cl (p.child .clock .arm) u)
    (h : CounterPoint p s u) (r : ShellNow.Reading)
    (run : CounterRun ShellNow.ARM64.model (p.child .clock .arm) u (.counter r) t) :
    WinFirst p s (ShellNow.result r) t := by
  have out := counterPost ShellNow.ARM64.verified entry run
  have below : ShellNow.ARM64.Frame (p.child .clock .arm) u.mem t.mem := by
    obtain ⟨hist,_,path⟩ := run
    exact ShellNow.ARM64.runFrame entry hist path
  have fr : MemoryFrame (transient .windows p) u.mem t.mem := by
    refine MemoryFrame.weaken below ?_
    intro v hit
    rcases hit with stack | dst
    · obtain ⟨within,lo⟩ := childBelow e.geometry bind.depth stack
      exact .inl ⟨within,.inl lo⟩
    · exact .inr ⟨dst.1,Nat.lt_of_lt_of_le dst.2 (Nat.add_le_add_left (by decide : 8 ≤ 48) _)⟩
  have broad : Frame .windows p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ hx => hx.imp And.left id))
  have stored := Stored.extend e.geometry h.stored fr
  have pos : t.pc = plus p.entry 44 :=
    Eq.trans (show t.pc = (p.child .clock .arm).ret from out.pc) (childRet e.linked bind)
  have keep : ABI u t := out.abi

  obtain ⟨live,_,sp,_,regs,vec,tp⟩ := keep
  have top : t.sp = p.frame .clock .windowsArm := by
    rw [sp,entry.sp]
    change p.frame .clock .windowsArm-0 = _
    simp
  exact ⟨⟨⟨broad,stored,live,top,(regs 18 (by decide) (by decide)).trans h.x18,
    fun j lo hi => (vec j lo hi).trans (h.vec j lo hi),tp.trans h.tp⟩,
    (regs 19 (by decide) (by decide)).trans h.arg,
    fun _ => (regs 20 (by decide) (by decide)).trans h.error⟩,pos,out.output⟩

theorem mono_windows {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (sample : Monotonic .windows) :
    Clock.Block (model .windows) p s ⟨.monotonic,sample.answer⟩
      (Clock.beginPlan p .windowsArm ++ Clock.monoPlan p .windowsArm ++ Clock.monoTestPlan p .windowsArm)
      (Clock.check (model .windows) (Failed .windows p s) (WinFirst p s) sample.read) := by
  intro cs ys post resume
  obtain ⟨cl,bind⟩ := (e.counter rfl).loaded
  obtain ⟨u,path,entry,point⟩ := counterEntry e bind
  have site : u.pc = (image .clock .windowsArm).counter+p.slide := entry.pc
  obtain ⟨_,away,api⟩ := e.geometry.counter rfl
  have early : (engine .windows p).pc u ≠ some p.ret :=
    fun eq => away (site.symm.trans (Option.some.inj eq))
  have gate : (engine .windows p).step u = some (.native none .counter) := by
    have n0 : (image .clock .windowsArm).counter+p.slide ≠ p.api 0 := api 0 (by decide)
    have n1 : (image .clock .windowsArm).counter+p.slide ≠ p.api 1 := api 1 (by decide)
    change advance .clock .windowsArm p u = _
    simp [advance,entry.live,site,platform,n0,n1] <;> rfl
  have ready : ClockProof.Ready .windows p u .counter .monotonic := by
    rw [ClockProof.Ready,if_pos rfl]
    exact ⟨rfl,rfl,cl,entry⟩
  cases sample with
  | windows r valid =>
    refine path.thenRun (ys := .native none .counter .monotonic :: ys) ?_
    refine .invoke early gate ready ?_ ?_
    · exact counterPossible ShellNow.ARM64.verified entry valid
    intro v step
    exact resume v (counterReturn e bind entry point r step)

end Quic.ShellTime.ARM64
