import Proofs.QuicShellClockX86Call

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem counterReturn {l cl : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (bind : CounterImage .x86 .clock p cl s.mem.read)
    (entry : ShellNow.X86_64.Loaded cl (p.child .clock .x86) u)
    (h : CounterPoint p s u) (r : ShellNow.Reading)
    (run : CounterRun ShellNow.X86_64.model (p.child .clock .x86) u (.counter r) t) :
    WinFirst p s (ShellNow.result r) t := by
  have out := counterPost ShellNow.X86_64.verified entry run
  have below : ShellNow.X86_64.Frame (p.child .clock .x86) u.mem t.mem := out.frame
  have fr : MemoryFrame (transient .windows p) u.mem t.mem := by
    refine MemoryFrame.weaken below ?_
    intro v hit
    rcases hit with stack | dst
    · obtain ⟨within,lo⟩ := childBelow e.geometry bind.depth stack
      exact .inl ⟨within,Nat.lt_of_lt_of_le lo (Nat.le_add_right _ _)⟩
    · exact .inr ⟨dst.1,Nat.lt_of_lt_of_le dst.2 (Nat.add_le_add_left (by decide : 8 ≤ 48) _)⟩
  have broad : Frame .windows p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ hx => hx.imp And.left id))
  have stored := Stored.extend e.geometry h.stored fr
  have pos : t.rip = plus p.entry 25 :=
    Eq.trans (show t.rip = (p.child .clock .x86).ret from out.pc) (childRet e.linked bind)
  have keep : ABI u t := out.abi

  obtain ⟨live,_,sp,rbx,_,_,_,_,_,df,fs,gs,csr⟩ := keep
  have top : t.regs.rsp = p.frame .clock .windowsX86 := by
    rw [sp,entry.sp]
    change p.frame .clock .windowsX86-8+8 = _
    bv_omega
  exact ⟨⟨⟨broad,stored,live,top,df,fs.trans h.fs,gs.trans h.gs,csr.trans h.csr⟩,
    rbx.trans h.arg,fun _ => trivial⟩,pos,out.output⟩

theorem mono_windows {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (sample : Monotonic .windows) :
    Clock.Block (model .windows) p s ⟨.monotonic,sample.answer⟩
      (Clock.beginPlan p .windowsX86 ++ Clock.monoPlan p .windowsX86 ++ Clock.monoTestPlan p .windowsX86)
      (Clock.check (model .windows) (Failed .windows p s) (WinFirst p s) sample.read) := by
  intro cs ys post resume
  obtain ⟨cl,bind⟩ := (e.counter rfl).loaded
  obtain ⟨u,path,entry,point⟩ := counterEntry e bind
  have site : u.rip = (image .clock .windowsX86).counter+p.slide := entry.pc
  obtain ⟨_,away,api⟩ := e.geometry.counter rfl
  have early : (engine .windows p).pc u ≠ some p.ret :=
    fun eq => away (site.symm.trans (Option.some.inj eq))
  have gate : (engine .windows p).step u = some (.native none .counter) := by
    have n0 : (image .clock .windowsX86).counter+p.slide ≠ p.api 0 := api 0 (by decide)
    have n1 : (image .clock .windowsX86).counter+p.slide ≠ p.api 1 := api 1 (by decide)
    change advance .clock .windowsX86 p u = _
    simp [advance,entry.live,site,platform,n0,n1] <;> rfl
  have ready : ClockProof.Ready .windows p u .counter .monotonic := by
    rw [ClockProof.Ready,if_pos rfl]
    exact ⟨rfl,rfl,cl,entry⟩
  cases sample with
  | windows r valid =>
    refine path.thenRun (ys := .native none .counter .monotonic :: ys) ?_
    refine .invoke early gate ready ?_ ?_
    · exact counterPossible ShellNow.X86_64.verified entry valid
    intro v step
    exact resume v (counterReturn e bind entry point r step)

end Quic.ShellTime.X86_64
