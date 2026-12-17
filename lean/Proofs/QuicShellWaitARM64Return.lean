import Proofs.QuicShellWaitARM64Call

namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (Resources)
variable {w : Resources}

def Returned (p : Key) (s : State) (w : Resources) (now : Word) (t : State) :=
  Armed .windows p s w t ∧ t.pc = plus p.entry 44 ∧
  t.mem.read64 (plus (p.frame .wait .windowsArm) 96) = now

theorem counterReturn {l cl : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (bind : CounterImage .arm .wait p cl s.mem.read8)
    (entry : ShellNow.ARM64.Loaded cl (p.child .wait .arm) u)
    (h : CounterPoint p w s u) (r : ShellNow.Reading)
    (run : CounterRun ShellNow.ARM64.model (p.child .wait .arm) u (.counter r) t) :
    Returned p s w (ShellNow.result r) t := by
  have out := counterPost ShellNow.ARM64.verified entry run
  have below : ShellNow.ARM64.Frame (p.child .wait .arm) u.mem t.mem := by
    obtain ⟨hist,_,path⟩ := run
    exact ShellNow.ARM64.runFrame entry hist path
  have fr : MemoryFrame (transient .windows p) u.mem t.mem := by
    refine MemoryFrame.weaken below ?_
    intro v hit
    rcases hit with stack | dst
    · obtain ⟨within,lo⟩ := childBelow e.geometry bind.depth stack
      exact ⟨within,.inl lo⟩
    · have room := e.geometry.room 96 8 (by decide) (by decide)
      have low := e.geometry.low
      have fn := e.geometry.frame_nat
      have valid : (Region.mk (p.frame .wait .windowsArm) 160).Valid := by
        change (p.frame .wait (profile .windows)).toNat + frameSize .wait (profile .windows) ≤ 2^64
        omega
      have addr := offset_nat valid (d := 96) (w := 8) (by change 96+8 ≤ 160; decide) (by decide)
      change (plus (p.frame .wait .windowsArm) 96).toNat = (p.frame .wait .windowsArm).toNat+96 at addr
      change (plus (p.frame .wait .windowsArm) 96).toNat ≤ v.toNat ∧
        v.toNat < (plus (p.frame .wait .windowsArm) 96).toNat+8 at dst
      refine ⟨⟨Nat.le_trans room.1 dst.1,Nat.lt_of_lt_of_le dst.2 room.2⟩,?_⟩
      exact .inr (Nat.le_trans (Nat.le_of_eq addr.symm) dst.1)
  have broad : Frame .windows p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ hx => hx.1))
  have stored := Stored.extend e.geometry h.stored fr
  have pos : t.pc = plus p.entry 44 :=
    Eq.trans (show t.pc = (p.child .wait .arm).ret from out.pc) (childRet e.linked bind)
  have keep : ABI u t := out.abi

  obtain ⟨live,_,sp,_,regs,vec,tp⟩ := keep
  have top : t.sp = p.frame .wait .windowsArm := by
    rw [sp,entry.sp]
    change p.frame .wait .windowsArm-0 = _
    simp
  exact ⟨⟨⟨broad,stored,live,top,(regs 18 (by decide) (by decide)).trans h.x18,
    fun j lo hi => (vec j lo hi).trans (h.vec j lo hi),tp.trans h.tp⟩,
    (regs 19 (by decide) (by decide)).trans h.arg,
    (regs 20 (by decide) (by decide)).trans h.deadline⟩,pos,out.output⟩

theorem mono_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) (sample : Monotonic .windows) :
    Wait.Block (model .windows) p s ⟨.monotonic,sample.answer⟩
      (Wait.beginPlan p .windowsArm ++ Wait.monoPlan p .windowsArm ++ Wait.monoTestPlan p .windowsArm)
      (Returned p s w (Wait.micros .windows sample.answer.expose)) := by
  intro cs ys post resume
  obtain ⟨cl,bind⟩ := (e.counter rfl).loaded
  obtain ⟨u,path,entry,point⟩ := counterEntry e input bind
  have site : u.pc = (image .wait .windowsArm).counter+p.slide := entry.pc
  obtain ⟨_,away,api⟩ := e.geometry.counter rfl
  have early : (engine .windows p).pc u ≠ some p.ret :=
    fun eq => away (site.symm.trans (Option.some.inj eq))
  have gate : (engine .windows p).step u = some (.native none .counter) := by
    have n0 : (image .wait .windowsArm).counter+p.slide ≠ p.api 0 := api 0 (by decide)
    have n1 : (image .wait .windowsArm).counter+p.slide ≠ p.api 1 := api 1 (by decide)
    change advance .wait .windowsArm p u = _
    simp [advance,entry.live,site,platform,n0,n1] <;> rfl
  have ready : Ready .windows p u .counter .monotonic := by
    rw [Ready,if_pos rfl]
    exact ⟨rfl,rfl,cl,entry⟩
  cases sample with
  | windows r valid =>
    refine path.thenRun (ys := .native none .counter .monotonic :: ys) ?_
    refine .invoke early gate ready ?_ ?_
    · exact counterPossible ShellNow.ARM64.verified entry valid
    intro v step
    exact resume v (counterReturn e bind entry point r step)

end Quic.ShellTime.ARM64.WaitProof
