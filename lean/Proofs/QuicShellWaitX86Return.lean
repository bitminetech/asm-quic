import Proofs.QuicShellWaitX86Call

namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (Resources)
variable {w : Resources}

def Returned (p : Key) (s : Cpu) (w : Resources) (now : Word) (t : Cpu) :=
  Armed .windows p s w t ∧ t.rip = plus p.entry 30 ∧
  t.mem.readSize .q (plus (p.frame .wait .windowsX86) 48) = now

theorem counterReturn {l cl : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (bind : CounterImage .x86 .wait p cl s.mem.read)
    (entry : ShellNow.X86_64.Loaded cl (p.child .wait .x86) u)
    (h : CounterPoint p w s u) (r : ShellNow.Reading)
    (run : CounterRun ShellNow.X86_64.model (p.child .wait .x86) u (.counter r) t) :
    Returned p s w (ShellNow.result r) t := by
  have out := counterPost ShellNow.X86_64.verified entry run
  have below : ShellNow.X86_64.Frame (p.child .wait .x86) u.mem t.mem := out.frame
  have fr : MemoryFrame (transient .windows p) u.mem t.mem := by
    refine MemoryFrame.weaken below ?_
    intro v hit
    rcases hit with stack | dst
    · obtain ⟨within,lo⟩ := childBelow e.geometry bind.depth stack
      exact ⟨within,Nat.lt_of_lt_of_le lo (Nat.le_add_right _ _)⟩
    · have room := e.geometry.room 48 8 (by decide) (by decide)
      have low := e.geometry.low
      have fn := e.geometry.frame_nat
      have valid : (Region.mk (p.frame .wait .windowsX86) 168).Valid := by
        change (p.frame .wait (profile .windows)).toNat + frameSize .wait (profile .windows) ≤ 2^64
        omega
      have addr := offset_nat valid (d := 48) (w := 8) (by change 48+8 ≤ 168; decide) (by decide)
      change (plus (p.frame .wait .windowsX86) 48).toNat = (p.frame .wait .windowsX86).toNat+48 at addr
      change (plus (p.frame .wait .windowsX86) 48).toNat ≤ v.toNat ∧
        v.toNat < (plus (p.frame .wait .windowsX86) 48).toNat+8 at dst
      refine ⟨⟨Nat.le_trans room.1 dst.1,Nat.lt_of_lt_of_le dst.2 room.2⟩,?_⟩
      change v.toNat < (p.frame .wait .windowsX86).toNat+120
      omega
  have broad : Frame .windows p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ hx => hx.1))
  have stored := Stored.extend e.geometry h.stored fr
  have pos : t.rip = plus p.entry 30 :=
    Eq.trans (show t.rip = (p.child .wait .x86).ret from out.pc) (childRet e.linked bind)
  have keep : ABI u t := out.abi

  obtain ⟨live,_,sp,rbx,rbp,_,_,_,_,df,fs,gs,csr⟩ := keep
  have top : t.regs.rsp = p.frame .wait .windowsX86 := by
    rw [sp,entry.sp]
    change p.frame .wait .windowsX86-8+8 = _
    bv_omega
  exact ⟨⟨⟨broad,stored,live,top,df,fs.trans h.fs,gs.trans h.gs,csr.trans h.csr⟩,
    rbx.trans h.arg,rbp.trans h.deadline⟩,pos,out.output⟩

theorem mono_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) (sample : Monotonic .windows) :
    Wait.Block (model .windows) p s ⟨.monotonic,sample.answer⟩
      (Wait.beginPlan p .windowsX86 ++ Wait.monoPlan p .windowsX86 ++ Wait.monoTestPlan p .windowsX86)
      (Returned p s w (Wait.micros .windows sample.answer.expose)) := by
  intro cs ys post resume
  obtain ⟨cl,bind⟩ := (e.counter rfl).loaded
  obtain ⟨u,path,entry,point⟩ := counterEntry e input bind
  have site : u.rip = (image .wait .windowsX86).counter+p.slide := entry.pc
  obtain ⟨_,away,api⟩ := e.geometry.counter rfl
  have early : (engine .windows p).pc u ≠ some p.ret :=
    fun eq => away (site.symm.trans (Option.some.inj eq))
  have gate : (engine .windows p).step u = some (.native none .counter) := by
    have n0 : (image .wait .windowsX86).counter+p.slide ≠ p.api 0 := api 0 (by decide)
    have n1 : (image .wait .windowsX86).counter+p.slide ≠ p.api 1 := api 1 (by decide)
    change advance .wait .windowsX86 p u = _
    simp [advance,entry.live,site,platform,n0,n1] <;> rfl
  have ready : Ready .windows p u .counter .monotonic := by
    rw [Ready,if_pos rfl]
    exact ⟨rfl,rfl,cl,entry⟩
  cases sample with
  | windows r valid =>
    refine path.thenRun (ys := .native none .counter .monotonic :: ys) ?_
    refine .invoke early gate ready ?_ ?_
    · exact counterPossible ShellNow.X86_64.verified entry valid
    intro v step
    exact resume v (counterReturn e bind entry point r step)

end Quic.ShellTime.X86_64.WaitProof
