import Proofs.QuicShellBindX86Nested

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

theorem modeEntry {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .x86 p .nonblock).entry (fcntlKey .x86 p .nonblock).ret)
    (inputs : t.regs.rdi = addr .macosX86 p ∧ t.regs.rsi = addr .macosX86 p+24)
    (data : t.mem.readSize .q (addr .macosX86 p) = fd)
    (arg1 : t.mem.readSize .q (addr .macosX86 p+8) = 4)
    (arg2 : t.mem.readSize .q (addr .macosX86 p+16) = 4)
    (valid : ShellBind.validHandle .macos fd) :
    FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,4,4⟩ := by
  obtain ⟨img,binding,al,api,code,canon⟩ := e.mac rfl .nonblock _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 145 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x1000145b1#64+l.slide = 0x100014520#64+l.slide+145
    bv_omega
  have bind : Binding cl p (.provider (.fcntl ⟨fd,4,4⟩)) .fcntl := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 145) 5 = plus p.entry 150
      simp [plus,BitVec.add_assoc]
  have desc : (ShellFcntl.X86_64.model).descriptor (fcntlKey .x86 p .nonblock) t = ⟨fd,4,4⟩ := by
    change ShellFcntl.Request.mk (t.mem.readSize .q (addr .macosX86 p)) (t.mem.readSize .q (addr .macosX86 p+8))
      (t.mem.readSize .q (addr .macosX86 p+16)) = _
    rw [data,arg1,arg2]
  refine ⟨desc,cl,bind,?_,?_⟩
  · exact ⟨img.geometry,link,h.sp,h.live,h.pc,h.df,h.ret,binding,al,api,code,canon,
      inputs⟩
  · change ShellFcntl.Permitted (descriptor ⟨fd,4,4⟩) ((ShellFcntl.X86_64.model).descriptor (fcntlKey .x86 p .nonblock) t)
    rw [desc];exact ⟨rfl,valid,.inl ⟨rfl,rfl⟩⟩

theorem flagEntry {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .x86 p .cloexec).entry (fcntlKey .x86 p .cloexec).ret)
    (inputs : t.regs.rdi = addr .macosX86 p ∧ t.regs.rsi = addr .macosX86 p+24)
    (data : t.mem.readSize .q (addr .macosX86 p) = fd)
    (arg1 : t.mem.readSize .q (addr .macosX86 p+8) = 2)
    (arg2 : t.mem.readSize .q (addr .macosX86 p+16) = 1)
    (valid : ShellBind.validHandle .macos fd) :
    FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,2,1⟩ := by
  obtain ⟨img,binding,al,api,code,canon⟩ := e.mac rfl .cloexec _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 198 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x1000145e6#64+l.slide = 0x100014520#64+l.slide+198
    bv_omega
  have bind : Binding cl p (.provider (.fcntl ⟨fd,2,1⟩)) .fcntl := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 198) 5 = plus p.entry 203
      simp [plus,BitVec.add_assoc]
  have desc : (ShellFcntl.X86_64.model).descriptor (fcntlKey .x86 p .cloexec) t = ⟨fd,2,1⟩ := by
    change ShellFcntl.Request.mk (t.mem.readSize .q (addr .macosX86 p)) (t.mem.readSize .q (addr .macosX86 p+8))
      (t.mem.readSize .q (addr .macosX86 p+16)) = _
    rw [data,arg1,arg2]
  refine ⟨desc,cl,bind,?_,?_⟩
  · exact ⟨img.geometry,link,h.sp,h.live,h.pc,h.df,h.ret,binding,al,api,code,canon,
      inputs⟩
  · change ShellFcntl.Permitted (descriptor ⟨fd,2,1⟩) ((ShellFcntl.X86_64.model).descriptor (fcntlKey .x86 p .cloexec) t)
    rw [desc];exact ⟨rfl,valid,.inr ⟨rfl,rfl⟩⟩

theorem startupEntry {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r none (winsockKey .x86 .startup p).entry (winsockKey .x86 .startup p).ret) :
    WinEntry (Winsock.X86_64.model .startup) p t 0 := by
  obtain ⟨img,binding,al,api,code,canon⟩ := e.win rfl .startup _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 73 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x14001f709#64+l.slide = 0x14001f6c0#64+l.slide+73
    bv_omega
  have bind : Binding cl p (winQuery .startup 0) .startup := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 73) 5 = plus p.entry 78
      simp [plus,BitVec.add_assoc]
  have desc : (Winsock.X86_64.model .startup).descriptor (winsockKey .x86 .startup p) t = 0 := rfl
  refine ⟨desc,cl,bind,?_,?_⟩
  · exact ⟨img.geometry,link,h.sp,h.live,h.pc,h.df,h.ret,binding,al,api,code,canon,
      by intro bad;cases bad⟩
  · change Winsock.Permitted .startup (winResources .startup 0) ((Winsock.X86_64.model .startup).descriptor (winsockKey .x86 .startup p) t)
    rw [desc];exact trivial

theorem resetEntry {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r (some fd) (winsockKey .x86 .reset p).entry (winsockKey .x86 .reset p).ret)
    (inputs : t.regs.rdi = addr .windowsX86 p ∧ t.regs.rsi = addr .windowsX86 p+8)
    (data : t.mem.readSize .q (addr .windowsX86 p) = fd)
    (valid : ShellBind.validHandle .windows fd) :
    WinEntry (Winsock.X86_64.model .reset) p t fd := by
  obtain ⟨img,binding,al,api,code,canon⟩ := e.win rfl .reset _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 191 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x14001f77f#64+l.slide = 0x14001f6c0#64+l.slide+191
    bv_omega
  have bind : Binding cl p (winQuery .reset fd) .reset := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 191) 5 = plus p.entry 196
      simp [plus,BitVec.add_assoc]
  have desc : (Winsock.X86_64.model .reset).descriptor (winsockKey .x86 .reset p) t = fd := data
  refine ⟨desc,cl,bind,?_,?_⟩
  · exact ⟨img.geometry,link,h.sp,h.live,h.pc,h.df,h.ret,binding,al,api,code,canon,
      fun _ => inputs⟩
  · change Winsock.Permitted .reset (winResources .reset fd) ((Winsock.X86_64.model .reset).descriptor (winsockKey .x86 .reset p) t)
    rw [desc];exact ⟨Nat.zero_lt_one,rfl,valid⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
