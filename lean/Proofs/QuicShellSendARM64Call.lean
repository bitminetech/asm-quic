import Proofs.QuicShellSendARM64Entry
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.ARM64.SendProof
open Quic.ShellSockaddr (OS)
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

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

variable {off next : Nat} {d : Packet} {fd : Word}

theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    arg + id * 40 + 16 = plus arg (16+40*id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

theorem call_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (h : Found .linux p s w off next d.socket fd u)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.encodePlan p d.socket.toNat .linuxArm) t ∧
      Entered .linux p s w off next fd t := by
  have g := e.geometry
  obtain ⟨small,word⟩ := Send.socketPosition (d := d) input hit
  let i := d.socket.toNat
  have addr : reg u 19 + reg u 9 * 40 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ small]
  have descriptor : u.mem.read64 (reg u 19 + reg u 9 * 40 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by unfold i;omega)).trans (Option.some.inj word)
  have can : u.mem.canRead (reg u 19 + reg u 9 * 40 + 16) 8 = true := by
    rw [addr]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 16+40*i)
      (w := 8) (by change _ ≤ 176;unfold i;omega) (by decide)))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 96 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 96,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4d37 t1
  have pc1 : t1.pc = plus p.entry 100 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 100,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400af8 t2
  have pc2 : t2.pc = plus p.entry 104 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 16)) = ⟨plus p.entry 104,4,Operand.data .send .linuxArm p (.buffer .read (16+40*i) 8)⟩ := by
    change (⟨t2.pc,4,[(.read,reg u 19 + reg u 9 * 40 + 16,8)]⟩ : Event) = _
    rw [pc2,addr]
    rfl
  let t4 := op910062c0 t3
  have pc3 : t3.pc = plus p.entry 108 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) = ⟨plus p.entry 108,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op910183e1 t4
  have pc4 : t4.pc = plus p.entry 112 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 112,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910203e2 t5
  have pc5 : t5.pc = plus p.entry 116 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 116,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 120 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 96 4 .none,cpu .send .linuxArm p 100 4 .none,cpu .send .linuxArm p 104 4 (.buffer .read (16+40*i) 8),cpu .send .linuxArm p 108 4 .none,cpu .send .linuxArm p 112 4 .none,cpu .send .linuxArm p 116 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨24,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨25,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4d37_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨26,by decide⟩
      (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400af8_eq _ t2 can]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨27,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910062c0_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨28,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op910183e1_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨29,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910203e2_eq _ t5]
    exact .nil _
  have atChild : t6.pc+(-856) = (image .send .linuxArm).adapter+p.slide := by
    have entry : p.entry = (image .send .linuxArm).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .send .linuxArm).entry+p.slide)+BitVec.ofNat 64 120+(-856) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : t6.pc+4 = plus p.entry (Send.adapterRet .linuxArm) := by
    change _ = plus p.entry 124
    rw [loc];simp [plus,BitVec.add_assoc]
  let v : State := {t6 with regs := t6.regs.write 30 (plus p.entry 124), pc := (image .send .linuxArm).adapter+p.slide}
  have updated : op97ffff2a t6 = v := by
    unfold op97ffff2a v
    rw [atChild,cont];rfl
  have edge : Segment (engine .linux p) p.ret t6 [cpu .send .linuxArm p 120 4 .none] v := by
    have ev : observe t6 (.bl (-856)) = ⟨plus p.entry 120,4,Operand.data .send .linuxArm p .none⟩ := by
      simp [observe,loc,Operand.data]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨30,by decide⟩
      (.bl (-856)) (by rfl) loc h.live (by intro eq; cases eq) ?_) ev
    rw [op97ffff2a_eq _ t6,updated]
    exact .nil _
  refine ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,rfl,rfl,?_,h.ctx,h.here,h.limit,
    h.row,descriptor,h.aligned,h.startAligned,h.x18,h.vec,h.tp⟩⟩
  change ShellSockaddr.Buffers.mk (reg u 22 + 24) (u.sp+96) (u.sp+128) = _
  rw [h.row,h.sp];rfl

theorem call_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (h : Found .macos p s w off next d.socket fd u)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.encodePlan p d.socket.toNat .macosArm) t ∧
      Entered .macos p s w off next fd t := by
  have g := e.geometry
  obtain ⟨small,word⟩ := Send.socketPosition (d := d) input hit
  let i := d.socket.toNat
  have addr : reg u 19 + reg u 9 * 40 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ small]
  have descriptor : u.mem.read64 (reg u 19 + reg u 9 * 40 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by unfold i;omega)).trans (Option.some.inj word)
  have can : u.mem.canRead (reg u 19 + reg u 9 * 40 + 16) 8 = true := by
    rw [addr]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 16+40*i)
      (w := 8) (by change _ ≤ 176;unfold i;omega) (by decide)))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 96 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 96,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4d37 t1
  have pc1 : t1.pc = plus p.entry 100 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 100,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400af8 t2
  have pc2 : t2.pc = plus p.entry 104 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 16)) = ⟨plus p.entry 104,4,Operand.data .send .macosArm p (.buffer .read (16+40*i) 8)⟩ := by
    change (⟨t2.pc,4,[(.read,reg u 19 + reg u 9 * 40 + 16,8)]⟩ : Event) = _
    rw [pc2,addr]
    rfl
  let t4 := op910062c0 t3
  have pc3 : t3.pc = plus p.entry 108 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) = ⟨plus p.entry 108,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op910183e1 t4
  have pc4 : t4.pc = plus p.entry 112 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 112,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910203e2 t5
  have pc5 : t5.pc = plus p.entry 116 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 116,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 120 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 96 4 .none,cpu .send .macosArm p 100 4 .none,cpu .send .macosArm p 104 4 (.buffer .read (16+40*i) 8),cpu .send .macosArm p 108 4 .none,cpu .send .macosArm p 112 4 .none,cpu .send .macosArm p 116 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨24,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨25,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4d37_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨26,by decide⟩
      (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400af8_eq _ t2 can]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨27,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910062c0_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨28,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op910183e1_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨29,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910203e2_eq _ t5]
    exact .nil _
  have atChild : t6.pc+(-920) = (image .send .macosArm).adapter+p.slide := by
    have entry : p.entry = (image .send .macosArm).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .send .macosArm).entry+p.slide)+BitVec.ofNat 64 120+(-920) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : t6.pc+4 = plus p.entry (Send.adapterRet .macosArm) := by
    change _ = plus p.entry 124
    rw [loc];simp [plus,BitVec.add_assoc]
  let v : State := {t6 with regs := t6.regs.write 30 (plus p.entry 124), pc := (image .send .macosArm).adapter+p.slide}
  have updated : op97ffff1a t6 = v := by
    unfold op97ffff1a v
    rw [atChild,cont];rfl
  have edge : Segment (engine .macos p) p.ret t6 [cpu .send .macosArm p 120 4 .none] v := by
    have ev : observe t6 (.bl (-920)) = ⟨plus p.entry 120,4,Operand.data .send .macosArm p .none⟩ := by
      simp [observe,loc,Operand.data]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨30,by decide⟩
      (.bl (-920)) (by rfl) loc h.live (by intro eq; cases eq) ?_) ev
    rw [op97ffff1a_eq _ t6,updated]
    exact .nil _
  refine ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,rfl,rfl,?_,h.ctx,h.here,h.limit,
    h.row,descriptor,h.aligned,h.startAligned,h.x18,h.vec,h.tp⟩⟩
  change ShellSockaddr.Buffers.mk (reg u 22 + 24) (u.sp+96) (u.sp+128) = _
  rw [h.row,h.sp];rfl

theorem call_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (h : Found .windows p s w off next d.socket fd u)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.encodePlan p d.socket.toNat .windowsArm) t ∧
      Entered .windows p s w off next fd t := by
  have g := e.geometry
  obtain ⟨small,word⟩ := Send.socketPosition (d := d) input hit
  let i := d.socket.toNat
  have addr : reg u 19 + reg u 9 * 40 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ small]
  have descriptor : u.mem.read64 (reg u 19 + reg u 9 * 40 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by unfold i;omega)).trans (Option.some.inj word)
  have can : u.mem.canRead (reg u 19 + reg u 9 * 40 + 16) 8 = true := by
    rw [addr]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 16+40*i)
      (w := 8) (by change _ ≤ 176;unfold i;omega) (by decide)))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 96 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 96,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4d37 t1
  have pc1 : t1.pc = plus p.entry 100 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 100,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400af8 t2
  have pc2 : t2.pc = plus p.entry 104 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 16)) = ⟨plus p.entry 104,4,Operand.data .send .windowsArm p (.buffer .read (16+40*i) 8)⟩ := by
    change (⟨t2.pc,4,[(.read,reg u 19 + reg u 9 * 40 + 16,8)]⟩ : Event) = _
    rw [pc2,addr]
    rfl
  let t4 := op910062c0 t3
  have pc3 : t3.pc = plus p.entry 108 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) = ⟨plus p.entry 108,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op910183e1 t4
  have pc4 : t4.pc = plus p.entry 112 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 112,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910203e2 t5
  have pc5 : t5.pc = plus p.entry 116 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 116,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 120 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 96 4 .none,cpu .send .windowsArm p 100 4 .none,cpu .send .windowsArm p 104 4 (.buffer .read (16+40*i) 8),cpu .send .windowsArm p 108 4 .none,cpu .send .windowsArm p 112 4 .none,cpu .send .windowsArm p 116 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨24,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨25,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4d37_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨26,by decide⟩
      (.ldr .W64 .X64 false (.gpr 24) (.Offset (.gpr 23) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400af8_eq _ t2 can]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨27,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) (.gpr 22) 24 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910062c0_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨28,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op910183e1_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨29,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910203e2_eq _ t5]
    exact .nil _
  have atChild : t6.pc+(-1000) = (image .send .windowsArm).adapter+p.slide := by
    have entry : p.entry = (image .send .windowsArm).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .send .windowsArm).entry+p.slide)+BitVec.ofNat 64 120+(-1000) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : t6.pc+4 = plus p.entry (Send.adapterRet .windowsArm) := by
    change _ = plus p.entry 124
    rw [loc];simp [plus,BitVec.add_assoc]
  let v : State := {t6 with regs := t6.regs.write 30 (plus p.entry 124), pc := (image .send .windowsArm).adapter+p.slide}
  have updated : op97ffff06 t6 = v := by
    unfold op97ffff06 v
    rw [atChild,cont];rfl
  have edge : Segment (engine .windows p) p.ret t6 [cpu .send .windowsArm p 120 4 .none] v := by
    have ev : observe t6 (.bl (-1000)) = ⟨plus p.entry 120,4,Operand.data .send .windowsArm p .none⟩ := by
      simp [observe,loc,Operand.data]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨30,by decide⟩
      (.bl (-1000)) (by rfl) loc h.live (by intro eq; cases eq) ?_) ev
    rw [op97ffff06_eq _ t6,updated]
    exact .nil _
  refine ⟨v,run.append edge,⟨h.broad,h.stored,h.live,h.sp,rfl,rfl,?_,h.ctx,h.here,h.limit,
    h.row,descriptor,h.aligned,h.startAligned,h.x18,h.vec,h.tp⟩⟩
  change ShellSockaddr.Buffers.mk (reg u 22 + 24) (u.sp+96) (u.sp+128) = _
  rw [h.row,h.sp];rfl

end Quic.ShellUDP.ARM64.SendProof
