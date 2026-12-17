import Proofs.QuicShellBindARM64Nested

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

theorem modeEntry {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .arm p .nonblock).entry (fcntlKey .arm p .nonblock).ret)
    (inputs : reg t 0 = addr .macosArm p ∧ reg t 1 = addr .macosArm p+24)
    (data : t.mem.read64 (addr .macosArm p) = fd)
    (arg1 : t.mem.read64 (addr .macosArm p+8) = 4)
    (arg2 : t.mem.read64 (addr .macosArm p+16) = 4)
    (valid : ShellBind.validHandle .macos fd) :
    FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,4,4⟩ := by
  obtain ⟨img,binding,al,api,slot,prog,stub⟩ := e.mac rfl .nonblock _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 148 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x100014184#64+l.slide = 0x1000140f0#64+l.slide+148
    bv_omega
  have bind : Binding cl p (.provider (.fcntl ⟨fd,4,4⟩)) .fcntl := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 148) 4 = plus p.entry 152
      simp [plus,BitVec.add_assoc]
  have room := fun v n (hit : inside ((fcntlKey .arm p .nonblock).stack .arm) v n) =>
    nestedRoom img.geometry.stackValid (by
      change 0 < _ + 32
      omega) (fun x hx => (img.stack x hx).1) hit
  have desc : (ShellFcntl.ARM64.model).descriptor (fcntlKey .arm p .nonblock) t = ⟨fd,4,4⟩ := by
    change ShellFcntl.Request.mk (t.mem.read64 (addr .macosArm p)) (t.mem.read64 (addr .macosArm p+8))
      (t.mem.read64 (addr .macosArm p+16)) = _
    rw [data,arg1,arg2]
  refine ⟨desc,cl,bind,?_,?_⟩
  · refine ⟨img.geometry,link,h.sp,h.live,h.pc,h.ret,al,api,prog,stub,binding,slot,?_,
      fun v n hv => h.broad.readable _ _ (e.stackRead v n (room v n hv)),?_⟩
    · refine ⟨inputs.1,inputs.2,?_,?_⟩
      · intro v hv
        have fit := e.geometry.room 96 24 (by decide) (by decide)
        change inside ⟨plus (p.frame .bind .macosArm) 96,24⟩ v 8 at hv
        exact h.broad.readable _ _ (e.stackRead _ _ ⟨Nat.le_trans fit.1 hv.1,Nat.le_trans hv.2 fit.2⟩)
      · rw [h.broad.writeable]
        change s.mem.canWrite (addr .macosArm p+24) 8 = true
        rw [show addr .macosArm p+24 = plus (p.frame .bind .macosArm) 120 by
          change p.frame .bind .macosArm+96+24 = p.frame .bind .macosArm+120
          rw [BitVec.add_assoc];rfl]
        exact e.stackWrite _ _ (e.geometry.room 120 8 (by decide) (by decide))
    · intro v n hv
      rw [h.broad.writeable];exact e.stackWrite v n (room v n hv)
  · change ShellFcntl.Permitted (descriptor ⟨fd,4,4⟩) ((ShellFcntl.ARM64.model).descriptor (fcntlKey .arm p .nonblock) t)
    rw [desc];exact ⟨rfl,valid,.inl ⟨rfl,rfl⟩⟩

theorem flagEntry {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Nested .macos p s t r (some fd) (fcntlKey .arm p .cloexec).entry (fcntlKey .arm p .cloexec).ret)
    (inputs : reg t 0 = addr .macosArm p ∧ reg t 1 = addr .macosArm p+24)
    (data : t.mem.read64 (addr .macosArm p) = fd)
    (arg1 : t.mem.read64 (addr .macosArm p+8) = 2)
    (arg2 : t.mem.read64 (addr .macosArm p+16) = 1)
    (valid : ShellBind.validHandle .macos fd) :
    FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,2,1⟩ := by
  obtain ⟨img,binding,al,api,slot,prog,stub⟩ := e.mac rfl .cloexec _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 188 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x1000141ac#64+l.slide = 0x1000140f0#64+l.slide+188
    bv_omega
  have bind : Binding cl p (.provider (.fcntl ⟨fd,2,1⟩)) .fcntl := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 188) 4 = plus p.entry 192
      simp [plus,BitVec.add_assoc]
  have room := fun v n (hit : inside ((fcntlKey .arm p .cloexec).stack .arm) v n) =>
    nestedRoom img.geometry.stackValid (by
      change 0 < _ + 32
      omega) (fun x hx => (img.stack x hx).1) hit
  have desc : (ShellFcntl.ARM64.model).descriptor (fcntlKey .arm p .cloexec) t = ⟨fd,2,1⟩ := by
    change ShellFcntl.Request.mk (t.mem.read64 (addr .macosArm p)) (t.mem.read64 (addr .macosArm p+8))
      (t.mem.read64 (addr .macosArm p+16)) = _
    rw [data,arg1,arg2]
  refine ⟨desc,cl,bind,?_,?_⟩
  · refine ⟨img.geometry,link,h.sp,h.live,h.pc,h.ret,al,api,prog,stub,binding,slot,?_,
      fun v n hv => h.broad.readable _ _ (e.stackRead v n (room v n hv)),?_⟩
    · refine ⟨inputs.1,inputs.2,?_,?_⟩
      · intro v hv
        have fit := e.geometry.room 96 24 (by decide) (by decide)
        change inside ⟨plus (p.frame .bind .macosArm) 96,24⟩ v 8 at hv
        exact h.broad.readable _ _ (e.stackRead _ _ ⟨Nat.le_trans fit.1 hv.1,Nat.le_trans hv.2 fit.2⟩)
      · rw [h.broad.writeable]
        change s.mem.canWrite (addr .macosArm p+24) 8 = true
        rw [show addr .macosArm p+24 = plus (p.frame .bind .macosArm) 120 by
          change p.frame .bind .macosArm+96+24 = p.frame .bind .macosArm+120
          rw [BitVec.add_assoc];rfl]
        exact e.stackWrite _ _ (e.geometry.room 120 8 (by decide) (by decide))
    · intro v n hv
      rw [h.broad.writeable];exact e.stackWrite v n (room v n hv)
  · change ShellFcntl.Permitted (descriptor ⟨fd,2,1⟩) ((ShellFcntl.ARM64.model).descriptor (fcntlKey .arm p .cloexec) t)
    rw [desc];exact ⟨rfl,valid,.inr ⟨rfl,rfl⟩⟩

theorem startupEntry {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r none (winsockKey .arm .startup p).entry (winsockKey .arm .startup p).ret) :
    WinEntry (Winsock.ARM64.model .startup) p t 0 := by
  obtain ⟨img,binding,al,api,slot,prog,stub⟩ := e.win rfl .startup _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 80 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x14001ce30#64+l.slide = 0x14001cde0#64+l.slide+80
    bv_omega
  have bind : Binding cl p (winQuery .startup 0) .startup := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 80) 4 = plus p.entry 84
      simp [plus,BitVec.add_assoc]
  have room := fun v n (hit : inside ((winsockKey .arm .startup p).stack .arm .startup) v n) =>
    nestedRoom img.geometry.stackValid (by
      change 0 < _ + 432
      omega) (fun x hx => (img.stack x hx).1) hit
  have desc : (Winsock.ARM64.model .startup).descriptor (winsockKey .arm .startup p) t = 0 := rfl
  refine ⟨desc,cl,bind,?_,?_⟩
  · refine ⟨img.geometry,link,h.sp,h.live,h.pc,h.ret,al,api,prog,stub,binding,slot,?_,
      fun v n hv => h.broad.readable _ _ (e.stackRead v n (room v n hv)),?_⟩
    · intro bad;cases bad
    · intro v n hv
      rw [h.broad.writeable];exact e.stackWrite v n (room v n hv)
  · change Winsock.Permitted .startup (winResources .startup 0) ((Winsock.ARM64.model .startup).descriptor (winsockKey .arm .startup p) t)
    rw [desc];exact trivial

theorem resetEntry {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Nested .windows p s t r (some fd) (winsockKey .arm .reset p).entry (winsockKey .arm .reset p).ret)
    (inputs : reg t 0 = addr .windowsArm p ∧ reg t 1 = addr .windowsArm p+8)
    (data : t.mem.read64 (addr .windowsArm p) = fd)
    (valid : ShellBind.validHandle .windows fd) :
    WinEntry (Winsock.ARM64.model .reset) p t fd := by
  obtain ⟨img,binding,al,api,slot,prog,stub⟩ := e.win rfl .reset _ (staticOf h.broad)
  obtain ⟨cl,slide,link⟩ := img.link
  have site : cl.actualCall = plus p.entry 180 := by
    rw [cl.callIdentity,link.caller,slide,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x14001ce94#64+l.slide = 0x14001cde0#64+l.slide+180
    bv_omega
  have bind : Binding cl p (winQuery .reset fd) .reset := by
    refine ⟨rfl,?_,?_,slide,site,?_,?_⟩
    · rw [link.entry];decide
    · rw [link.caller];rfl
    · rw [cl.entryIdentity,slide]
    · rw [site];change plus (plus p.entry 180) 4 = plus p.entry 184
      simp [plus,BitVec.add_assoc]
  have room := fun v n (hit : inside ((winsockKey .arm .reset p).stack .arm .reset) v n) =>
    nestedRoom img.geometry.stackValid (by
      change 0 < _ + 48
      omega) (fun x hx => (img.stack x hx).1) hit
  have desc : (Winsock.ARM64.model .reset).descriptor (winsockKey .arm .reset p) t = fd := data
  refine ⟨desc,cl,bind,?_,?_⟩
  · refine ⟨img.geometry,link,h.sp,h.live,h.pc,h.ret,al,api,prog,stub,binding,slot,?_,
      fun v n hv => h.broad.readable _ _ (e.stackRead v n (room v n hv)),?_⟩
    · intro _; refine ⟨inputs.1,inputs.2,?_,?_⟩
      · exact h.broad.readable _ _ (e.stackRead _ _ (e.geometry.room 96 8 (by decide) (by decide)))
      · rw [h.broad.writeable]
        change s.mem.canWrite (addr .windowsArm p+8) 8 = true
        rw [show addr .windowsArm p+8 = plus (p.frame .bind .windowsArm) 104 by
          change p.frame .bind .windowsArm+96+8 = p.frame .bind .windowsArm+104
          rw [BitVec.add_assoc];rfl]
        exact e.stackWrite _ _ (e.geometry.room 104 8 (by decide) (by decide))
    · intro v n hv
      rw [h.broad.writeable];exact e.stackWrite v n (room v n hv)
  · change Winsock.Permitted .reset (winResources .reset fd) ((Winsock.ARM64.model .reset).descriptor (winsockKey .arm .reset p) t)
    rw [desc];exact ⟨Nat.zero_lt_one,rfl,valid⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
