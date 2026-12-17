import Proofs.QuicShellBindARM64HelperEntry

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

theorem modeReturned {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .arm p .nonblock).entry (fcntlKey .arm p .nonblock).ret)
    (entry : FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,4,4⟩)
    (run : FcntlRun ShellFcntl.ARM64.model p env t ⟨fd,4,4⟩ u) :
    Positioned .macos p s u 152 r (some fd) ∧
      reg u 0 = 0 ∧ u.mem.read64 (addr .macosArm p+24) = env.nonblock.zeroExtend 64 ∧
      u.mem.read64 (addr .macosArm p) = fd := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.mac rfl .nonblock _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (fcntlKey .arm p .nonblock).ret = plus p.entry 152 := by
    have link : ShellFcntl.ARM64.Loaded cl (fcntlKey .arm p .nonblock) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : ShellFcntl.ARM64.Loaded cl (fcntlKey .arm p .nonblock) t := ent.1
  obtain ⟨a,v,_,_,lead,_,_,reply,fixed,tail,_⟩ := run
  obtain ⟨head,_,_,_,before⟩ := ShellFcntl.ARM64.reach loaded
  obtain ⟨_,ha⟩ := lead.unique head
  subst a
  obtain ⟨y,tr,out,can,slot⟩ := ShellFcntl.ARM64.finishFullFrame loaded reply
  obtain ⟨_,hy⟩ := tail.unique tr
  subst y
  have abi : ABI t u := out.abi
  let allowed := fun x => ((fcntlKey .arm p .nonblock).stack .arm).Contains x ∨ (fcntlKey .arm p .nonblock).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    refine ⟨?_,congrFun abi.2.2.2.1,can⟩
    intro x no
    by_cases hx : (fcntlKey .arm p .nonblock).slotRegion.Contains x
    · exact (slot x hx).trans ((fixed x hx).trans (before.outside x (loaded.geometry.protectedSlot x hx).1))
    exact out.frame x (fun hit => hit.elim (fun a => no (.inl a)) (fun h => h.elim (fun a => no (.inr a)) hx))
  have outPtr : addr .macosArm p+24 = plus (p.frame .bind (profile .macos)) 120 := by
    change p.frame .bind (profile .macos)+96+24 = p.frame .bind (profile .macos)+120
    rw [BitVec.add_assoc];rfl
  have base : (addr .macosArm p+24).toNat = (p.frame .bind (profile .macos)).toNat+120 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .macos p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,.inl low⟩
    change (addr .macosArm p+24).toNat ≤ x.toNat ∧ x.toNat < (addr .macosArm p+24).toNat+8 at near
    rw [base] at near
    have fit := g.room 120 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    right;omega
  have status : reg u 0 = 0 := out.status
  have answer : u.mem.read64 (addr .macosArm p+24) = env.nonblock.zeroExtend 64 := out.output
  refine ⟨h.restore g abi fr cont,status,answer,?_⟩
  have first : t.mem.read64 (addr .macosArm p) = fd := congrArg ShellFcntl.Request.fd desc
  refine (MemoryFrame.read64 changed _ ?_).trans first
  intro i hi hit
  have equal : addr .macosArm p + BitVec.ofNat 64 i = plus (p.frame .bind (profile .macos)) (96+i) := by
    simp [addr,addrOffset,plus,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  rw [equal] at hit
  have idx := frameOffset g (d := 96+i) (by change _ < 144;omega)
  rcases hit with a|a
  · have lt := (img.stack _ a).2
    change _ < (p.frame .bind (profile .macos)).toNat at lt
    omega
  · have lo : (addr .macosArm p+24).toNat ≤ (plus (p.frame .bind (profile .macos)) (96+i)).toNat := a.1
    omega

theorem flagReturned {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .arm p .cloexec).entry (fcntlKey .arm p .cloexec).ret)
    (entry : FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,2,1⟩)
    (run : FcntlRun ShellFcntl.ARM64.model p env t ⟨fd,2,1⟩ u) :
    Positioned .macos p s u 192 r (some fd) ∧
      reg u 0 = 0 ∧ u.mem.read64 (addr .macosArm p+24) = env.cloexec.zeroExtend 64 := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.mac rfl .cloexec _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (fcntlKey .arm p .cloexec).ret = plus p.entry 192 := by
    have link : ShellFcntl.ARM64.Loaded cl (fcntlKey .arm p .cloexec) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : ShellFcntl.ARM64.Loaded cl (fcntlKey .arm p .cloexec) t := ent.1
  obtain ⟨a,v,_,_,lead,_,_,reply,fixed,tail,_⟩ := run
  obtain ⟨head,_,_,_,before⟩ := ShellFcntl.ARM64.reach loaded
  obtain ⟨_,ha⟩ := lead.unique head
  subst a
  obtain ⟨y,tr,out,can,slot⟩ := ShellFcntl.ARM64.finishFullFrame loaded reply
  obtain ⟨_,hy⟩ := tail.unique tr
  subst y
  have abi : ABI t u := out.abi
  let allowed := fun x => ((fcntlKey .arm p .cloexec).stack .arm).Contains x ∨ (fcntlKey .arm p .cloexec).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    refine ⟨?_,congrFun abi.2.2.2.1,can⟩
    intro x no
    by_cases hx : (fcntlKey .arm p .cloexec).slotRegion.Contains x
    · exact (slot x hx).trans ((fixed x hx).trans (before.outside x (loaded.geometry.protectedSlot x hx).1))
    exact out.frame x (fun hit => hit.elim (fun a => no (.inl a)) (fun h => h.elim (fun a => no (.inr a)) hx))
  have outPtr : addr .macosArm p+24 = plus (p.frame .bind (profile .macos)) 120 := by
    change p.frame .bind (profile .macos)+96+24 = p.frame .bind (profile .macos)+120
    rw [BitVec.add_assoc];rfl
  have base : (addr .macosArm p+24).toNat = (p.frame .bind (profile .macos)).toNat+120 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .macos p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,.inl low⟩
    change (addr .macosArm p+24).toNat ≤ x.toNat ∧ x.toNat < (addr .macosArm p+24).toNat+8 at near
    rw [base] at near
    have fit := g.room 120 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    right;omega
  have status : reg u 0 = 0 := out.status
  have answer : u.mem.read64 (addr .macosArm p+24) = env.cloexec.zeroExtend 64 := out.output
  exact ⟨h.restore g abi fr cont,status,answer⟩

theorem startupReturned {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r none (winsockKey .arm .startup p).entry (winsockKey .arm .startup p).ret)
    (entry : WinEntry (Winsock.ARM64.model .startup) p t 0)
    (run : WinRun (Winsock.ARM64.model .startup) p env t 0 u) :
    Positioned .windows p s u 84 r none ∧
      reg u 0 = env.startup.zeroExtend 64 := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.win rfl .startup _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (winsockKey .arm .startup p).ret = plus p.entry 84 := by
    have link : Winsock.ARM64.Loaded .startup cl (winsockKey .arm .startup p) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : Winsock.ARM64.Loaded .startup cl (winsockKey .arm .startup p) t := ent.1
  obtain ⟨hist,resource,path,eq⟩ := run
  have value : hist.code = env.startup := eq
  obtain ⟨out,_⟩ := Winsock.ARM64.startup_verified.all _ _ _ _ _ _ _ ent path
  obtain ⟨a,v,lead,_,_,_,reply,_,tail,_⟩ := path
  obtain ⟨_,ha⟩ := lead.unique (Winsock.ARM64.startupHead loaded).1
  subst a
  obtain ⟨y,tr,_,can⟩ := Winsock.ARM64.startupFinishFullFrame loaded reply
  obtain ⟨_,hy⟩ := tail.unique tr
  subst y
  have abi : ABI t u := out.abi
  let allowed := fun x => ((winsockKey .arm .startup p).stack .arm .startup).Contains x ∨ (winsockKey .arm .startup p).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    refine ⟨?_,congrFun abi.2.2.2.1,can⟩
    intro x no
    exact out.frame x (fun hit => no (hit.imp_right And.right))
  have outPtr : addr .windowsArm p+8 = plus (p.frame .bind (profile .windows)) 104 := by
    change p.frame .bind (profile .windows)+96+8 = p.frame .bind (profile .windows)+104
    rw [BitVec.add_assoc];rfl
  have base : (addr .windowsArm p+8).toNat = (p.frame .bind (profile .windows)).toNat+104 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .windows p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,.inl low⟩
    change (addr .windowsArm p+8).toNat ≤ x.toNat ∧ x.toNat < (addr .windowsArm p+8).toNat+8 at near
    rw [base] at near
    have fit := g.room 104 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    right;omega
  exact ⟨h.restore g abi fr cont,out.status.trans (congrArg (fun c : BitVec 32 => c.zeroExtend 64) value)⟩

theorem resetReturned {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r (some fd) (winsockKey .arm .reset p).entry (winsockKey .arm .reset p).ret)
    (entry : WinEntry (Winsock.ARM64.model .reset) p t fd)
    (run : WinRun (Winsock.ARM64.model .reset) p env t fd u) :
    Positioned .windows p s u 184 r (some fd) := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.win rfl .reset _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (winsockKey .arm .reset p).ret = plus p.entry 184 := by
    have link : Winsock.ARM64.Loaded .reset cl (winsockKey .arm .reset p) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : Winsock.ARM64.Loaded .reset cl (winsockKey .arm .reset p) t := ent.1
  obtain ⟨hist,resource,path,eq⟩ := run
  have value : hist.code = env.reset := eq
  obtain ⟨out,_⟩ := Winsock.ARM64.reset_verified.all _ _ _ _ _ _ _ ent path
  obtain ⟨a,v,lead,_,_,_,reply,_,tail,_⟩ := path
  obtain ⟨_,ha⟩ := lead.unique (Winsock.ARM64.resetHead loaded).1
  subst a
  obtain ⟨y,tr,_,can⟩ := Winsock.ARM64.resetFinishFullFrame loaded reply
  obtain ⟨_,hy⟩ := tail.unique tr
  subst y
  have abi : ABI t u := out.abi
  let allowed := fun x => ((winsockKey .arm .reset p).stack .arm .reset).Contains x ∨ (winsockKey .arm .reset p).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    refine ⟨?_,congrFun abi.2.2.2.1,can⟩
    intro x no
    exact out.frame x (fun hit => no (hit.imp_right And.right))
  have outPtr : addr .windowsArm p+8 = plus (p.frame .bind (profile .windows)) 104 := by
    change p.frame .bind (profile .windows)+96+8 = p.frame .bind (profile .windows)+104
    rw [BitVec.add_assoc];rfl
  have base : (addr .windowsArm p+8).toNat = (p.frame .bind (profile .windows)).toNat+104 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .windows p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,.inl low⟩
    change (addr .windowsArm p+8).toNat ≤ x.toNat ∧ x.toNat < (addr .windowsArm p+8).toNat+8 at near
    rw [base] at near
    have fit := g.room 104 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    right;omega
  exact h.restore g abi fr cont

end Quic.ShellUDP.Bind.ARM64.BindProof
