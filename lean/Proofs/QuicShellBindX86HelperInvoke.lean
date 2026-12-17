import Proofs.QuicShellBindX86HelperReturn

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem fcntlPossible {p : ShellFcntl.Key} (u : Cpu) (code : BitVec 32) : ∃ v, ShellFcntl.X86_64.Reply p u code v ∧ v.mem = u.mem := by
  refine ⟨{u with regs := {u.regs with rax := code.zeroExtend 64, rsp := u.regs.rsp+8}, rip := u.mem.readSize .q u.regs.rsp, ms := none, flags := {u.flags with df := false}},
    ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,fun _ _ => rfl⟩,rfl⟩
  simp [BitVec.zeroExtend]

theorem modeInvoke {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env) (h : Nested .macos p s t r (some fd) (fcntlKey .x86 p .nonblock).entry (fcntlKey .x86 p .nonblock).ret)
    (entry : FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,4,4⟩) :
    Block (model .macos) p t env (.provider (.fcntl ⟨fd,4,4⟩))
      [.native none (.child .fcntl) (.provider (.fcntl ⟨fd,4,4⟩))]
      (fun u => Positioned .macos p s u 150 r (some fd) ∧
      u.regs.rax = 0 ∧ u.mem.readSize .q (addr .macosX86 p+24) = env.nonblock.zeroExtend 64 ∧
      u.mem.readSize .q (addr .macosX86 p) = fd) := by
  intro cs ys post tail
  have member : (.fcntl,(ShellFcntl.image .x86).entry) ∈ (image .bind .macosX86).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .macos p env) (port := .child .fcntl) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have loaded : ShellFcntl.X86_64.Loaded cl (fcntlKey .x86 p .nonblock) t := ent.1
    obtain ⟨head,api,_⟩ := ShellFcntl.X86_64.reach loaded
    obtain ⟨v,reply,fixed⟩ := fcntlPossible (p := (fcntlKey .x86 p .nonblock)) (ShellFcntl.X86_64.entryState t) env.nonblock
    obtain ⟨u,tr,out⟩ := ShellFcntl.X86_64.finish loaded reply
    have ok : ShellFcntl.Allowed env.nonblock := grants.nonblock (by decide)
    refine ⟨u,_,v,_,_,head,api,ok,reply,?_,tr,out.pc⟩
    exact fun x _ => congrArg (fun m : Mem => m.read x) fixed
  · exact fun u run => tail u (modeReturned (env := env) e h entry run)

theorem flagInvoke {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env) (h : Nested .macos p s t r (some fd) (fcntlKey .x86 p .cloexec).entry (fcntlKey .x86 p .cloexec).ret)
    (entry : FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,2,1⟩) :
    Block (model .macos) p t env (.provider (.fcntl ⟨fd,2,1⟩))
      [.native none (.child .fcntl) (.provider (.fcntl ⟨fd,2,1⟩))]
      (fun u => Positioned .macos p s u 203 r (some fd) ∧
      u.regs.rax = 0 ∧ u.mem.readSize .q (addr .macosX86 p+24) = env.cloexec.zeroExtend 64) := by
  intro cs ys post tail
  have member : (.fcntl,(ShellFcntl.image .x86).entry) ∈ (image .bind .macosX86).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .macos p env) (port := .child .fcntl) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have loaded : ShellFcntl.X86_64.Loaded cl (fcntlKey .x86 p .cloexec) t := ent.1
    obtain ⟨head,api,_⟩ := ShellFcntl.X86_64.reach loaded
    obtain ⟨v,reply,fixed⟩ := fcntlPossible (p := (fcntlKey .x86 p .cloexec)) (ShellFcntl.X86_64.entryState t) env.cloexec
    obtain ⟨u,tr,out⟩ := ShellFcntl.X86_64.finish loaded reply
    have ok : ShellFcntl.Allowed env.cloexec := grants.cloexec rfl
    refine ⟨u,_,v,_,_,head,api,ok,reply,?_,tr,out.pc⟩
    exact fun x _ => congrArg (fun m : Mem => m.read x) fixed
  · exact fun u run => tail u (flagReturned (env := env) e h entry run)

theorem startupInvoke {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env) (h : Nested .windows p s t r none (winsockKey .x86 .startup p).entry (winsockKey .x86 .startup p).ret)
    (entry : WinEntry (Winsock.X86_64.model .startup) p t 0) :
    Block (model .windows) p t env (winQuery .startup 0)
      [.native none (.child .startup) (winQuery .startup 0)]
      (fun u => Positioned .windows p s u 78 r none ∧
      u.regs.rax = env.startup.zeroExtend 64) := by
  intro cs ys post tail
  have member : (.startup,(Winsock.image .x86 .startup).entry) ∈ (image .bind .windowsX86).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .windows p env) (port := .child .startup) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have ok : Winsock.Allowed .startup env.startup := trivial
    obtain ⟨_,a,arr⟩ := Winsock.X86_64.startup_verified _ _ _ ent.1
    obtain ⟨v,reply⟩ := arr.possible _ ok
    obtain ⟨u,tr,out⟩ := arr.finish _ ok v reply
    let op := (Winsock.X86_64.model .startup).arguments a
    let hist : Winsock.History := ⟨(Winsock.X86_64.model .startup).lead (winsockKey .x86 .startup p),op,
      env.startup,(Winsock.X86_64.model .startup).tail (winsockKey .x86 .startup p)⟩
    exact ⟨u,hist,Winsock.effect op (winResources .startup 0) env.startup,
      ⟨a,v,arr.prefixRun,arr.pc,rfl,ok,reply,rfl,tr,out.pc⟩,rfl⟩
  · exact fun u run => tail u (startupReturned (env := env) e h entry run)

theorem resetInvoke {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env) (h : Nested .windows p s t r (some fd) (winsockKey .x86 .reset p).entry (winsockKey .x86 .reset p).ret)
    (entry : WinEntry (Winsock.X86_64.model .reset) p t fd) :
    Block (model .windows) p t env (winQuery .reset fd)
      [.native none (.child .reset) (winQuery .reset fd)]
      (fun u => Positioned .windows p s u 196 r (some fd)) := by
  intro cs ys post tail
  have member : (.reset,(Winsock.image .x86 .reset).entry) ∈ (image .bind .windowsX86).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .windows p env) (port := .child .reset) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have ok : Winsock.Allowed .reset env.reset := grants.reset rfl
    obtain ⟨_,a,arr⟩ := Winsock.X86_64.reset_verified _ _ _ ent.1
    obtain ⟨v,reply⟩ := arr.possible _ ok
    obtain ⟨u,tr,out⟩ := arr.finish _ ok v reply
    let op := (Winsock.X86_64.model .reset).arguments a
    let hist : Winsock.History := ⟨(Winsock.X86_64.model .reset).lead (winsockKey .x86 .reset p),op,
      env.reset,(Winsock.X86_64.model .reset).tail (winsockKey .x86 .reset p)⟩
    exact ⟨u,hist,Winsock.effect op (winResources .reset fd) env.reset,
      ⟨a,v,arr.prefixRun,arr.pc,rfl,ok,reply,rfl,tr,out.pc⟩,rfl⟩
  · exact fun u run => tail u (resetReturned (env := env) e h entry run)

end Quic.ShellUDP.Bind.X86_64.BindProof
