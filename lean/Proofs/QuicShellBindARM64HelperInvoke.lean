import Proofs.QuicShellBindARM64HelperReturn

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem fcntlPossible {p : ShellFcntl.Key} (u : State) (code : BitVec 32) : ∃ v, ShellFcntl.ARM64.Reply p u code v ∧ v.mem = u.mem := by
  refine ⟨{u with regs := u.regs.write 0 (code.zeroExtend 64), pc := reg u 30, status := .Running}, ⟨rfl,rfl,rfl,⟨?_,fun _ _ _ => rfl,rfl⟩,?_,fun _ _ => rfl,rfl,fun _ _ h => h⟩,rfl⟩
  · intro j h _
    have n : j ≠ 0#5 := by intro he;subst j;contradiction
    simp [ShellFcntl.ARM64.reg, RegFile.write, RegFile.read,n]
  · simp [ShellFcntl.ARM64.reg, RegFile.write, RegFile.read,BitVec.zeroExtend]

theorem modeInvoke {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env) (h : Nested .macos p s t r (some fd) (fcntlKey .arm p .nonblock).entry (fcntlKey .arm p .nonblock).ret)
    (entry : FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,4,4⟩) :
    Block (model .macos) p t env (.provider (.fcntl ⟨fd,4,4⟩))
      [.native none (.child .fcntl) (.provider (.fcntl ⟨fd,4,4⟩))]
      (fun u => Positioned .macos p s u 152 r (some fd) ∧
      reg u 0 = 0 ∧ u.mem.read64 (addr .macosArm p+24) = env.nonblock.zeroExtend 64 ∧
      u.mem.read64 (addr .macosArm p) = fd) := by
  intro cs ys post tail
  have member : (.fcntl,(ShellFcntl.image .arm).entry) ∈ (image .bind .macosArm).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .macos p env) (port := .child .fcntl) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have loaded : ShellFcntl.ARM64.Loaded cl (fcntlKey .arm p .nonblock) t := ent.1
    obtain ⟨head,api,_⟩ := ShellFcntl.ARM64.reach loaded
    obtain ⟨v,reply,fixed⟩ := fcntlPossible (p := (fcntlKey .arm p .nonblock)) (ShellFcntl.ARM64.entryState t) env.nonblock
    obtain ⟨u,tr,out⟩ := ShellFcntl.ARM64.finish loaded reply
    have ok : ShellFcntl.Allowed env.nonblock := grants.nonblock (by decide)
    refine ⟨u,_,v,_,_,head,api,ok,reply,?_,tr,out.pc⟩
    exact fun x _ => congrArg (fun m : Memory => m.read8 x) fixed
  · exact fun u run => tail u (modeReturned (env := env) e h entry run)

theorem flagInvoke {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env) (h : Nested .macos p s t r (some fd) (fcntlKey .arm p .cloexec).entry (fcntlKey .arm p .cloexec).ret)
    (entry : FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,2,1⟩) :
    Block (model .macos) p t env (.provider (.fcntl ⟨fd,2,1⟩))
      [.native none (.child .fcntl) (.provider (.fcntl ⟨fd,2,1⟩))]
      (fun u => Positioned .macos p s u 192 r (some fd) ∧
      reg u 0 = 0 ∧ u.mem.read64 (addr .macosArm p+24) = env.cloexec.zeroExtend 64) := by
  intro cs ys post tail
  have member : (.fcntl,(ShellFcntl.image .arm).entry) ∈ (image .bind .macosArm).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .macos p env) (port := .child .fcntl) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have loaded : ShellFcntl.ARM64.Loaded cl (fcntlKey .arm p .cloexec) t := ent.1
    obtain ⟨head,api,_⟩ := ShellFcntl.ARM64.reach loaded
    obtain ⟨v,reply,fixed⟩ := fcntlPossible (p := (fcntlKey .arm p .cloexec)) (ShellFcntl.ARM64.entryState t) env.cloexec
    obtain ⟨u,tr,out⟩ := ShellFcntl.ARM64.finish loaded reply
    have ok : ShellFcntl.Allowed env.cloexec := grants.cloexec rfl
    refine ⟨u,_,v,_,_,head,api,ok,reply,?_,tr,out.pc⟩
    exact fun x _ => congrArg (fun m : Memory => m.read8 x) fixed
  · exact fun u run => tail u (flagReturned (env := env) e h entry run)

theorem startupInvoke {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env) (h : Nested .windows p s t r none (winsockKey .arm .startup p).entry (winsockKey .arm .startup p).ret)
    (entry : WinEntry (Winsock.ARM64.model .startup) p t 0) :
    Block (model .windows) p t env (winQuery .startup 0)
      [.native none (.child .startup) (winQuery .startup 0)]
      (fun u => Positioned .windows p s u 84 r none ∧
      reg u 0 = env.startup.zeroExtend 64) := by
  intro cs ys post tail
  have member : (.startup,(Winsock.image .arm .startup).entry) ∈ (image .bind .windowsArm).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .windows p env) (port := .child .startup) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have ok : Winsock.Allowed .startup env.startup := trivial
    obtain ⟨_,a,arr⟩ := Winsock.ARM64.startup_verified _ _ _ ent.1
    obtain ⟨v,reply⟩ := arr.possible _ ok
    obtain ⟨u,tr,out⟩ := arr.finish _ ok v reply
    let op := (Winsock.ARM64.model .startup).arguments a
    let hist : Winsock.History := ⟨(Winsock.ARM64.model .startup).lead (winsockKey .arm .startup p),op,
      env.startup,(Winsock.ARM64.model .startup).tail (winsockKey .arm .startup p)⟩
    exact ⟨u,hist,Winsock.effect op (winResources .startup 0) env.startup,
      ⟨a,v,arr.prefixRun,arr.pc,rfl,ok,reply,rfl,tr,out.pc⟩,rfl⟩
  · exact fun u run => tail u (startupReturned (env := env) e h entry run)

theorem resetInvoke {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env) (h : Nested .windows p s t r (some fd) (winsockKey .arm .reset p).entry (winsockKey .arm .reset p).ret)
    (entry : WinEntry (Winsock.ARM64.model .reset) p t fd) :
    Block (model .windows) p t env (winQuery .reset fd)
      [.native none (.child .reset) (winQuery .reset fd)]
      (fun u => Positioned .windows p s u 184 r (some fd)) := by
  intro cs ys post tail
  have member : (.reset,(Winsock.image .arm .reset).entry) ∈ (image .bind .windowsArm).children := by decide
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry member h.live h.pc
  refine Executes.invoke (eng := engine .windows p env) (port := .child .reset) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨rfl,rfl,entry⟩
  · obtain ⟨desc,cl,bind,ent⟩ := entry
    have ok : Winsock.Allowed .reset env.reset := grants.reset rfl
    obtain ⟨_,a,arr⟩ := Winsock.ARM64.reset_verified _ _ _ ent.1
    obtain ⟨v,reply⟩ := arr.possible _ ok
    obtain ⟨u,tr,out⟩ := arr.finish _ ok v reply
    let op := (Winsock.ARM64.model .reset).arguments a
    let hist : Winsock.History := ⟨(Winsock.ARM64.model .reset).lead (winsockKey .arm .reset p),op,
      env.reset,(Winsock.ARM64.model .reset).tail (winsockKey .arm .reset p)⟩
    exact ⟨u,hist,Winsock.effect op (winResources .reset fd) env.reset,
      ⟨a,v,arr.prefixRun,arr.pc,rfl,ok,reply,rfl,tr,out.pc⟩,rfl⟩
  · exact fun u run => tail u (resetReturned (env := env) e h entry run)

end Quic.ShellUDP.Bind.ARM64.BindProof
