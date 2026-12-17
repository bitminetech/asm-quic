import Proofs.QuicShellBindX86HelperEntry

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

theorem modeReturned {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .x86 p .nonblock).entry (fcntlKey .x86 p .nonblock).ret)
    (entry : FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,4,4⟩)
    (run : FcntlRun ShellFcntl.X86_64.model p env t ⟨fd,4,4⟩ u) :
    Positioned .macos p s u 150 r (some fd) ∧
      u.regs.rax = 0 ∧ u.mem.readSize .q (addr .macosX86 p+24) = env.nonblock.zeroExtend 64 ∧
      u.mem.readSize .q (addr .macosX86 p) = fd := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.mac rfl .nonblock _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (fcntlKey .x86 p .nonblock).ret = plus p.entry 150 := by
    have link : ShellFcntl.X86_64.Loaded cl (fcntlKey .x86 p .nonblock) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : ShellFcntl.X86_64.Loaded cl (fcntlKey .x86 p .nonblock) t := ent.1
  obtain ⟨a,v,_,_,lead,_,_,reply,fixed,tail,_⟩ := run
  obtain ⟨head,_,_,_,before⟩ := ShellFcntl.X86_64.reach loaded
  obtain ⟨_,ha⟩ := lead.unique head
  subst a
  obtain ⟨y,tr,out,slot⟩ := ShellFcntl.X86_64.finishFullFrame loaded reply
  obtain ⟨_,hy⟩ := tail.unique tr
  subst y
  have abi : ABI t u := out.abi
  let allowed := fun x => ((fcntlKey .x86 p .nonblock).stack .x86).Contains x ∨ (fcntlKey .x86 p .nonblock).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    intro x no
    by_cases hx : (fcntlKey .x86 p .nonblock).slotRegion.Contains x
    · exact (slot x hx).trans ((fixed x hx).trans (before x (loaded.geometry.protectedSlot x hx).1))
    exact out.frame x (fun hit => hit.elim (fun a => no (.inl a)) (fun h => h.elim (fun a => no (.inr a)) hx))
  have outPtr : addr .macosX86 p+24 = plus (p.frame .bind (profile .macos)) 24 := by
    change p.frame .bind (profile .macos)+0+24 = p.frame .bind (profile .macos)+24
    rw [BitVec.add_assoc];rfl
  have base : (addr .macosX86 p+24).toNat = (p.frame .bind (profile .macos)).toNat+24 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .macos p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)⟩
    change (addr .macosX86 p+24).toNat ≤ x.toNat ∧ x.toNat < (addr .macosX86 p+24).toNat+8 at near
    rw [base] at near
    have fit := g.room 24 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change x.toNat < (p.frame .bind (profile .macos)).toNat+56
    omega
  have status : u.regs.rax = 0 := out.status
  have answer : u.mem.readSize .q (addr .macosX86 p+24) = env.nonblock.zeroExtend 64 := out.output
  refine ⟨h.restore g abi fr cont,status,answer,?_⟩
  have first : t.mem.readSize .q (addr .macosX86 p) = fd := congrArg ShellFcntl.Request.fd desc
  refine (MemoryFrame.read64 changed _ ?_).trans first
  intro i hi hit
  have equal : addr .macosX86 p + BitVec.ofNat 64 i = plus (p.frame .bind (profile .macos)) (0+i) := by
    simp [addr,addrOffset,plus,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl
  rw [equal] at hit
  have idx := frameOffset g (d := 0+i) (by change _ < 104;omega)
  rcases hit with a|a
  · have lt := (img.stack _ a).2
    change _ < (p.frame .bind (profile .macos)).toNat at lt
    omega
  · have lo : (addr .macosX86 p+24).toNat ≤ (plus (p.frame .bind (profile .macos)) (0+i)).toNat := a.1
    omega

theorem flagReturned {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .x86 p .cloexec).entry (fcntlKey .x86 p .cloexec).ret)
    (entry : FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,2,1⟩)
    (run : FcntlRun ShellFcntl.X86_64.model p env t ⟨fd,2,1⟩ u) :
    Positioned .macos p s u 203 r (some fd) ∧
      u.regs.rax = 0 ∧ u.mem.readSize .q (addr .macosX86 p+24) = env.cloexec.zeroExtend 64 := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.mac rfl .cloexec _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (fcntlKey .x86 p .cloexec).ret = plus p.entry 203 := by
    have link : ShellFcntl.X86_64.Loaded cl (fcntlKey .x86 p .cloexec) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : ShellFcntl.X86_64.Loaded cl (fcntlKey .x86 p .cloexec) t := ent.1
  obtain ⟨a,v,_,_,lead,_,_,reply,fixed,tail,_⟩ := run
  obtain ⟨head,_,_,_,before⟩ := ShellFcntl.X86_64.reach loaded
  obtain ⟨_,ha⟩ := lead.unique head
  subst a
  obtain ⟨y,tr,out,slot⟩ := ShellFcntl.X86_64.finishFullFrame loaded reply
  obtain ⟨_,hy⟩ := tail.unique tr
  subst y
  have abi : ABI t u := out.abi
  let allowed := fun x => ((fcntlKey .x86 p .cloexec).stack .x86).Contains x ∨ (fcntlKey .x86 p .cloexec).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    intro x no
    by_cases hx : (fcntlKey .x86 p .cloexec).slotRegion.Contains x
    · exact (slot x hx).trans ((fixed x hx).trans (before x (loaded.geometry.protectedSlot x hx).1))
    exact out.frame x (fun hit => hit.elim (fun a => no (.inl a)) (fun h => h.elim (fun a => no (.inr a)) hx))
  have outPtr : addr .macosX86 p+24 = plus (p.frame .bind (profile .macos)) 24 := by
    change p.frame .bind (profile .macos)+0+24 = p.frame .bind (profile .macos)+24
    rw [BitVec.add_assoc];rfl
  have base : (addr .macosX86 p+24).toNat = (p.frame .bind (profile .macos)).toNat+24 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .macos p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)⟩
    change (addr .macosX86 p+24).toNat ≤ x.toNat ∧ x.toNat < (addr .macosX86 p+24).toNat+8 at near
    rw [base] at near
    have fit := g.room 24 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change x.toNat < (p.frame .bind (profile .macos)).toNat+56
    omega
  have status : u.regs.rax = 0 := out.status
  have answer : u.mem.readSize .q (addr .macosX86 p+24) = env.cloexec.zeroExtend 64 := out.output
  exact ⟨h.restore g abi fr cont,status,answer⟩

theorem startupReturned {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r none (winsockKey .x86 .startup p).entry (winsockKey .x86 .startup p).ret)
    (entry : WinEntry (Winsock.X86_64.model .startup) p t 0)
    (run : WinRun (Winsock.X86_64.model .startup) p env t 0 u) :
    Positioned .windows p s u 78 r none ∧
      u.regs.rax = env.startup.zeroExtend 64 := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.win rfl .startup _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (winsockKey .x86 .startup p).ret = plus p.entry 78 := by
    have link : Winsock.X86_64.Loaded .startup cl (winsockKey .x86 .startup p) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : Winsock.X86_64.Loaded .startup cl (winsockKey .x86 .startup p) t := ent.1
  obtain ⟨hist,resource,path,eq⟩ := run
  have value : hist.code = env.startup := eq
  obtain ⟨out,_⟩ := Winsock.X86_64.startup_verified.all _ _ _ _ _ _ _ ent path
  have abi : ABI t u := out.abi
  let allowed := fun x => ((winsockKey .x86 .startup p).stack .x86 .startup).Contains x ∨ (winsockKey .x86 .startup p).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    intro x no
    exact out.frame x (fun hit => no (hit.imp_right And.right))
  have outPtr : addr .windowsX86 p+8 = plus (p.frame .bind (profile .windows)) 56 := by
    change p.frame .bind (profile .windows)+48+8 = p.frame .bind (profile .windows)+56
    rw [BitVec.add_assoc];rfl
  have base : (addr .windowsX86 p+8).toNat = (p.frame .bind (profile .windows)).toNat+56 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .windows p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)⟩
    change (addr .windowsX86 p+8).toNat ≤ x.toNat ∧ x.toNat < (addr .windowsX86 p+8).toNat+8 at near
    rw [base] at near
    have fit := g.room 56 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change x.toNat < (p.frame .bind (profile .windows)).toNat+88
    omega
  exact ⟨h.restore g abi fr cont,out.status.trans (congrArg (fun c : BitVec 32 => c.zeroExtend 64) value)⟩

theorem resetReturned {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r (some fd) (winsockKey .x86 .reset p).entry (winsockKey .x86 .reset p).ret)
    (entry : WinEntry (Winsock.X86_64.model .reset) p t fd)
    (run : WinRun (Winsock.X86_64.model .reset) p env t fd u) :
    Positioned .windows p s u 196 r (some fd) := by
  obtain ⟨desc,cl,bind,ent⟩ := entry
  have img := (e.win rfl .reset _ (staticOf h.broad)).1
  have g := e.geometry
  have cont : (winsockKey .x86 .reset p).ret = plus p.entry 196 := by
    have link : Winsock.X86_64.Loaded .reset cl (winsockKey .x86 .reset p) t := ent.1
    exact link.linked.target.trans bind.next
  have loaded : Winsock.X86_64.Loaded .reset cl (winsockKey .x86 .reset p) t := ent.1
  obtain ⟨hist,resource,path,eq⟩ := run
  have value : hist.code = env.reset := eq
  obtain ⟨out,_⟩ := Winsock.X86_64.reset_verified.all _ _ _ _ _ _ _ ent path
  have abi : ABI t u := out.abi
  let allowed := fun x => ((winsockKey .x86 .reset p).stack .x86 .reset).Contains x ∨ (winsockKey .x86 .reset p).outSlot.Contains x
  have changed : MemoryFrame allowed t.mem u.mem := by
    intro x no
    exact out.frame x (fun hit => no (hit.imp_right And.right))
  have outPtr : addr .windowsX86 p+8 = plus (p.frame .bind (profile .windows)) 56 := by
    change p.frame .bind (profile .windows)+48+8 = p.frame .bind (profile .windows)+56
    rw [BitVec.add_assoc];rfl
  have base : (addr .windowsX86 p+8).toNat = (p.frame .bind (profile .windows)).toNat+56 := by
    rw [outPtr];exact frameOffset g (by decide)
  have fr : MemoryFrame (transient .windows p) t.mem u.mem := by
    refine MemoryFrame.weaken changed ?_
    intro x hit
    rcases hit with deep|near
    · obtain ⟨stack,low⟩ := img.stack x deep
      exact ⟨stack,Nat.lt_of_lt_of_le low (Nat.le_add_right _ _)⟩
    change (addr .windowsX86 p+8).toNat ≤ x.toNat ∧ x.toNat < (addr .windowsX86 p+8).toNat+8 at near
    rw [base] at near
    have fit := g.room 56 8 (by decide) (by decide)
    unfold inside at fit
    rw [frameOffset g (by decide)] at fit
    refine ⟨⟨by omega,by omega⟩,?_⟩
    change x.toNat < (p.frame .bind (profile .windows)).toNat+88
    omega
  exact h.restore g abi fr cont

end Quic.ShellUDP.Bind.X86_64.BindProof
