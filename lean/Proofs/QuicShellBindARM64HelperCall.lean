import Proofs.QuicShellBindARM64HelperInvoke
import Proofs.QuicShellBindARM64HelperArgs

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

theorem jump_mode {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 148 r (some fd))
    (valid : ShellBind.validHandle .macos fd)
    (inputs : reg u 0 = addr .macosArm p ∧ reg u 1 = addr .macosArm p+24)
    (data0 : u.mem.read64 (addr .macosArm p) = fd)
    (data1 : u.mem.read64 (addr .macosArm p+8) = 4)
    (data2 : u.mem.read64 (addr .macosArm p+16) = 4) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 148 4 .none] t ∧
      Nested .macos p s t r (some fd) (fcntlKey .arm p .nonblock).entry (fcntlKey .arm p .nonblock).ret ∧
      FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,4,4⟩ := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 152 = (fcntlKey .arm p .nonblock).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change 0x1000140f0#64+l.slide+152 = 0x100014184#64+l.slide+4
    bv_omega
  have atChild : u.pc+(-516) = (fcntlKey .arm p .nonblock).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change (0x1000140f0#64+l.slide)+148+(-516) = 0x100013f80#64+l.slide
    bv_omega
  have cont : u.pc+4 = plus p.entry 152 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff7f u
  have atCall : u.pc = plus p.entry 148 := loc
  have callEvent : observe u (.bl (-516)) = ⟨plus p.entry 148,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 148 4 .none] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨37,by decide⟩
      (.bl (-516)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff7f_eq _ u]
    exact .nil _
  have nested : Nested .macos p s v r (some fd) (fcntlKey .arm p .nonblock).entry (fcntlKey .arm p .nonblock).ret :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.live,by
      exact h.sp.trans (BitVec.sub_zero _).symm,
      atChild,cont.trans back,h.x18,h.vec,h.tp⟩
  refine ⟨v,edge,nested,modeEntry e nested inputs data0 data1 data2 valid⟩

theorem jump_flag {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 188 r (some fd))
    (valid : ShellBind.validHandle .macos fd)
    (inputs : reg u 0 = addr .macosArm p ∧ reg u 1 = addr .macosArm p+24)
    (data0 : u.mem.read64 (addr .macosArm p) = fd)
    (data1 : u.mem.read64 (addr .macosArm p+8) = 2)
    (data2 : u.mem.read64 (addr .macosArm p+16) = 1) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 188 4 .none] t ∧
      Nested .macos p s t r (some fd) (fcntlKey .arm p .cloexec).entry (fcntlKey .arm p .cloexec).ret ∧
      FcntlEntry ShellFcntl.ARM64.model p t ⟨fd,2,1⟩ := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 192 = (fcntlKey .arm p .cloexec).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change 0x1000140f0#64+l.slide+192 = 0x1000141ac#64+l.slide+4
    bv_omega
  have atChild : u.pc+(-556) = (fcntlKey .arm p .cloexec).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change (0x1000140f0#64+l.slide)+188+(-556) = 0x100013f80#64+l.slide
    bv_omega
  have cont : u.pc+4 = plus p.entry 192 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff75 u
  have atCall : u.pc = plus p.entry 188 := loc
  have callEvent : observe u (.bl (-556)) = ⟨plus p.entry 188,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 188 4 .none] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨47,by decide⟩
      (.bl (-556)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff75_eq _ u]
    exact .nil _
  have nested : Nested .macos p s v r (some fd) (fcntlKey .arm p .cloexec).entry (fcntlKey .arm p .cloexec).ret :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.live,by
      exact h.sp.trans (BitVec.sub_zero _).symm,
      atChild,cont.trans back,h.x18,h.vec,h.tp⟩
  refine ⟨v,edge,nested,flagEntry e nested inputs data0 data1 data2 valid⟩

theorem jump_startup {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 80 r none) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 80 4 .none] t ∧
      Nested .windows p s t r none (winsockKey .arm .startup p).entry (winsockKey .arm .startup p).ret ∧
      WinEntry (Winsock.ARM64.model .startup) p t 0 := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 84 = (winsockKey .arm .startup p).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change 0x14001cde0#64+l.slide+84 = 0x14001ce30#64+l.slide+4
    bv_omega
  have atChild : u.pc+(-624) = (winsockKey .arm .startup p).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change (0x14001cde0#64+l.slide)+80+(-624) = 0x14001cbc0#64+l.slide
    bv_omega
  have cont : u.pc+4 = plus p.entry 84 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff64 u
  have atCall : u.pc = plus p.entry 80 := loc
  have callEvent : observe u (.bl (-624)) = ⟨plus p.entry 80,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 80 4 .none] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨20,by decide⟩
      (.bl (-624)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff64_eq _ u]
    exact .nil _
  have nested : Nested .windows p s v r none (winsockKey .arm .startup p).entry (winsockKey .arm .startup p).ret :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.live,by
      exact h.sp.trans (BitVec.sub_zero _).symm,
      atChild,cont.trans back,h.x18,h.vec,h.tp⟩
  exact ⟨v,edge,nested,startupEntry e nested⟩

theorem jump_reset {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 180 r (some fd))
    (valid : ShellBind.validHandle .windows fd)
    (inputs : reg u 0 = addr .windowsArm p ∧ reg u 1 = addr .windowsArm p+8)
    (data0 : u.mem.read64 (addr .windowsArm p) = fd) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 180 4 .none] t ∧
      Nested .windows p s t r (some fd) (winsockKey .arm .reset p).entry (winsockKey .arm .reset p).ret ∧
      WinEntry (Winsock.ARM64.model .reset) p t fd := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 184 = (winsockKey .arm .reset p).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change 0x14001cde0#64+l.slide+184 = 0x14001ce94#64+l.slide+4
    bv_omega
  have atChild : u.pc+(-676) = (winsockKey .arm .reset p).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change (0x14001cde0#64+l.slide)+180+(-676) = 0x14001cbf0#64+l.slide
    bv_omega
  have cont : u.pc+4 = plus p.entry 184 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff57 u
  have atCall : u.pc = plus p.entry 180 := loc
  have callEvent : observe u (.bl (-676)) = ⟨plus p.entry 180,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 180 4 .none] v := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨45,by decide⟩
      (.bl (-676)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff57_eq _ u]
    exact .nil _
  have nested : Nested .windows p s v r (some fd) (winsockKey .arm .reset p).entry (winsockKey .arm .reset p).ret :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,h.broad,h.stored,h.live,by
      exact h.sp.trans (BitVec.sub_zero _).symm,
      atChild,cont.trans back,h.x18,h.vec,h.tp⟩
  refine ⟨v,edge,nested,resetEntry e nested inputs data0 valid⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
