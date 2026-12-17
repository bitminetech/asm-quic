import Proofs.QuicShellReceiveARM64Args
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem prepare_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (h : Space .linux p s w past i off fd u)
    (hit : w.sockets[i]? = some fd) (k : Nat) :
    ∃ t, Segment (engine .linux p env) p.ret u (preparePlan p .linuxArm) t ∧
      Prepared .linux p s w past i off fd 136 .kernel (.recvfrom k off (ShellReceive.request .linux fd)) t := by
  have g := e.geometry
  have sp : u.sp = p.frame .receive .linuxArm := h.sp
  have cursor : reg u 20 + reg u 11 + reg u 10 = plus p.list off := by
    rw [h.list,h.offset,h.used,BitVec.add_assoc,h.log.position]
    rfl
  have scratch : MemoryFrame (transient .linux p) u.mem
      (u.mem.write32 (u.sp+128) 32) := by
    rw [sp]
    exact MemoryFrame.weaken (lengthWrite u.mem (lenPtr .linuxArm p)) (lenSafe (os := .linux) g)
  have broad : Frame .linux p s.mem (u.mem.write32 (u.sp+128) 32) :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken scratch (fun _ hit => .inl hit.1))
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [sp];exact alignedFrame (os := .linux) g)
  have can : u.mem.canWrite (u.sp+128) 4 = true := by
    rw [h.broad.writeable,sp]
    exact e.stackWrite (lenPtr .linuxArm p) 4 (lengthRoom g)
  let t1 := op8b0b0297 u
  have pc0 : u.pc = plus p.entry 92 := h.pc
  have ev0 : observe u (.addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 11) .LSL 0) = ⟨plus p.entry 92,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op8b0a02f7 t1
  have pc1 : t1.pc = plus p.entry 96 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 10) .LSL 0) = ⟨plus p.entry 96,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opd2800409 t2
  have pc2 : t2.pc = plus p.entry 100 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 9) 32 0) = ⟨plus p.entry 100,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opb90083e9 t3
  have pc3 : t3.pc = plus p.entry 104 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .W32 (.gpr 9) (.Offset .sp 128)) = ⟨plus p.entry 104,4,Operand.data .receive .linuxArm p (.frame .write 128 4)⟩ := by
    have base : t3.sp = p.frame .receive .linuxArm := sp
    simp [base,plus,observe,pc3,Operand.data,State.readReg64,MemWidth.bytes]
  let t5 := opaa1603e0 t4
  have pc4 : t4.pc = plus p.entry 108 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 108,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910102e1 t5
  have pc5 : t5.pc = plus p.entry 112 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 64 false) = ⟨plus p.entry 112,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := opd2810002 t6
  have pc6 : t6.pc = plus p.entry 116 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.moveWide .W64 .MOVZ (.gpr 2) 2048 0) = ⟨plus p.entry 116,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := opd2800803 t7
  have pc7 : t7.pc = plus p.entry 120 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.moveWide .W64 .MOVZ (.gpr 3) 64 0) = ⟨plus p.entry 120,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  let t9 := op910183e4 t8
  have pc8 : t8.pc = plus p.entry 124 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) = ⟨plus p.entry 124,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  let t10 := op910203e5 t9
  have pc9 : t9.pc = plus p.entry 128 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have ev9 : observe t9 (.addSubImm .W64 .ADD (.gpr 5) .sp 128 false) = ⟨plus p.entry 128,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc9,Operand.data]
  let t11 := opd28019e8 t10
  have pc10 : t10.pc = plus p.entry 132 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have ev10 : observe t10 (.moveWide .W64 .MOVZ (.gpr 8) 207 0) = ⟨plus p.entry 132,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have loc : t11.pc = plus p.entry 136 := by
    change t10.pc+4 = _
    rw [pc10];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 92 4 .none,cpu .receive .linuxArm p 96 4 .none,cpu .receive .linuxArm p 100 4 .none,cpu .receive .linuxArm p 104 4 (.frame .write 128 4),cpu .receive .linuxArm p 108 4 .none,cpu .receive .linuxArm p 112 4 .none,cpu .receive .linuxArm p 116 4 .none,cpu .receive .linuxArm p 120 4 .none,cpu .receive .linuxArm p 124 4 .none,cpu .receive .linuxArm p 128 4 .none,cpu .receive .linuxArm p 132 4 .none] t11 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨23,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 11) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op8b0b0297_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨24,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 10) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b0a02f7_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨25,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 32 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800409_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨26,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 128)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opb90083e9_eq _ t3 align can]
    refine congrStep (bodyStep (t := t4) e broad ⟨27,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opaa1603e0_eq _ t4]
    refine congrStep (bodyStep (t := t5) e broad ⟨28,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 64 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910102e1_eq _ t5]
    refine congrStep (bodyStep (t := t6) e broad ⟨29,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 2) 2048 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opd2810002_eq _ t6]
    refine congrStep (bodyStep (t := t7) e broad ⟨30,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 3) 64 0) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [opd2800803_eq _ t7]
    refine congrStep (bodyStep (t := t8) e broad ⟨31,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) (by rfl) pc8 h.live (by intro h;cases h) ?_) ev8
    rw [op910183e4_eq _ t8]
    refine congrStep (bodyStep (t := t9) e broad ⟨32,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 5) .sp 128 false) (by rfl) pc9 h.live (by intro h;cases h) ?_) ev9
    rw [op910203e5_eq _ t9]
    refine congrStep (bodyStep (t := t10) e broad ⟨33,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 207 0) (by rfl) pc10 h.live (by intro h;cases h) ?_) ev10
    rw [opd28019e8_eq _ t10]
    exact .nil _
  obtain ⟨fr,stored,log⟩ := afterScratch (t := t11) g h.toLoopState scratch
  have ptr : reg t11 23 = plus p.list off := cursor
  refine ⟨t11,run,⟨⟨⟨fr,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.list,h.index,log⟩,
    hit,h.handle,ptr,h.room,?_⟩⟩
  have source : (args t11).source = (buffers .linuxArm p off).input := by
    exact congrArg (fun x => x+96) sp
  have len : (args t11).addrlen = lenPtr .linuxArm p := by
    exact (congrArg (fun x => x+128) sp)
  have data : (args t11).data = plus p.list off+64 :=
    congrArg (fun x => x+64) ptr
  refine ⟨⟨rfl,rfl⟩,h.handle,data,rfl,rfl,rfl,source,len,?_,rfl,?_,?_,?_⟩
  · rw [len]
    change t11.mem.readSized .W32 false (p.frame .receive .linuxArm+128) = 32
    rw [← sp]
    exact lengthValue u.mem (u.sp+128)
  · rw [data];exact dataRoom g h.room
  · rw [source];exact sourceRoom g off
  · rw [len];exact lengthRoom g


theorem prepare_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (h : Space .macos p s w past i off fd u)
    (hit : w.sockets[i]? = some fd) (k : Nat) :
    ∃ t, Segment (engine .macos p env) p.ret u (preparePlan p .macosArm) t ∧
      Prepared .macos p s w past i off fd 132 .first (.recvfrom k off (ShellReceive.request .macos fd)) t := by
  have g := e.geometry
  have sp : u.sp = p.frame .receive .macosArm := h.sp
  have cursor : reg u 20 + reg u 11 + reg u 10 = plus p.list off := by
    rw [h.list,h.offset,h.used,BitVec.add_assoc,h.log.position]
    rfl
  have scratch : MemoryFrame (transient .macos p) u.mem
      (u.mem.write32 (u.sp+128) 32) := by
    rw [sp]
    exact MemoryFrame.weaken (lengthWrite u.mem (lenPtr .macosArm p)) (lenSafe (os := .macos) g)
  have broad : Frame .macos p s.mem (u.mem.write32 (u.sp+128) 32) :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken scratch (fun _ hit => .inl hit.1))
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [sp];exact alignedFrame (os := .macos) g)
  have can : u.mem.canWrite (u.sp+128) 4 = true := by
    rw [h.broad.writeable,sp]
    exact e.stackWrite (lenPtr .macosArm p) 4 (lengthRoom g)
  let t1 := op8b0b0297 u
  have pc0 : u.pc = plus p.entry 92 := h.pc
  have ev0 : observe u (.addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 11) .LSL 0) = ⟨plus p.entry 92,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op8b0a02f7 t1
  have pc1 : t1.pc = plus p.entry 96 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 10) .LSL 0) = ⟨plus p.entry 96,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52800409 t2
  have pc2 : t2.pc = plus p.entry 100 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 9) 32 0) = ⟨plus p.entry 100,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opb90083e9 t3
  have pc3 : t3.pc = plus p.entry 104 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .W32 (.gpr 9) (.Offset .sp 128)) = ⟨plus p.entry 104,4,Operand.data .receive .macosArm p (.frame .write 128 4)⟩ := by
    have base : t3.sp = p.frame .receive .macosArm := sp
    simp [base,plus,observe,pc3,Operand.data,State.readReg64,MemWidth.bytes]
  let t5 := opaa1603e0 t4
  have pc4 : t4.pc = plus p.entry 108 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 108,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910102e1 t5
  have pc5 : t5.pc = plus p.entry 112 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 64 false) = ⟨plus p.entry 112,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := opd2810002 t6
  have pc6 : t6.pc = plus p.entry 116 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.moveWide .W64 .MOVZ (.gpr 2) 2048 0) = ⟨plus p.entry 116,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := op52801003 t7
  have pc7 : t7.pc = plus p.entry 120 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.moveWide .W32 .MOVZ (.gpr 3) 128 0) = ⟨plus p.entry 120,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  let t9 := op910183e4 t8
  have pc8 : t8.pc = plus p.entry 124 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) = ⟨plus p.entry 124,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  let t10 := op910203e5 t9
  have pc9 : t9.pc = plus p.entry 128 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have ev9 : observe t9 (.addSubImm .W64 .ADD (.gpr 5) .sp 128 false) = ⟨plus p.entry 128,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have loc : t10.pc = plus p.entry 132 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 92 4 .none,cpu .receive .macosArm p 96 4 .none,cpu .receive .macosArm p 100 4 .none,cpu .receive .macosArm p 104 4 (.frame .write 128 4),cpu .receive .macosArm p 108 4 .none,cpu .receive .macosArm p 112 4 .none,cpu .receive .macosArm p 116 4 .none,cpu .receive .macosArm p 120 4 .none,cpu .receive .macosArm p 124 4 .none,cpu .receive .macosArm p 128 4 .none] t10 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨23,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 11) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op8b0b0297_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨24,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 10) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b0a02f7_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨25,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 32 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52800409_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨26,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 128)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opb90083e9_eq _ t3 align can]
    refine congrStep (bodyStep (t := t4) e broad ⟨27,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opaa1603e0_eq _ t4]
    refine congrStep (bodyStep (t := t5) e broad ⟨28,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 64 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910102e1_eq _ t5]
    refine congrStep (bodyStep (t := t6) e broad ⟨29,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 2) 2048 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opd2810002_eq _ t6]
    refine congrStep (bodyStep (t := t7) e broad ⟨30,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 3) 128 0) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [op52801003_eq _ t7]
    refine congrStep (bodyStep (t := t8) e broad ⟨31,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) (by rfl) pc8 h.live (by intro h;cases h) ?_) ev8
    rw [op910183e4_eq _ t8]
    refine congrStep (bodyStep (t := t9) e broad ⟨32,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 5) .sp 128 false) (by rfl) pc9 h.live (by intro h;cases h) ?_) ev9
    rw [op910203e5_eq _ t9]
    exact .nil _
  obtain ⟨fr,stored,log⟩ := afterScratch (t := t10) g h.toLoopState scratch
  have ptr : reg t10 23 = plus p.list off := cursor
  refine ⟨t10,run,⟨⟨⟨fr,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.list,h.index,log⟩,
    hit,h.handle,ptr,h.room,?_⟩⟩
  have source : (args t10).source = (buffers .macosArm p off).input := by
    exact congrArg (fun x => x+96) sp
  have len : (args t10).addrlen = lenPtr .macosArm p := by
    exact (congrArg (fun x => x+128) sp)
  have data : (args t10).data = plus p.list off+64 :=
    congrArg (fun x => x+64) ptr
  refine ⟨rfl,h.handle,data,rfl,rfl,rfl,source,len,?_,rfl,?_,?_,?_⟩
  · rw [len]
    change t10.mem.readSized .W32 false (p.frame .receive .macosArm+128) = 32
    rw [← sp]
    exact lengthValue u.mem (u.sp+128)
  · rw [data];exact dataRoom g h.room
  · rw [source];exact sourceRoom g off
  · rw [len];exact lengthRoom g


theorem prepare_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (h : Space .windows p s w past i off fd u)
    (hit : w.sockets[i]? = some fd) (k : Nat) :
    ∃ t, Segment (engine .windows p env) p.ret u (preparePlan p .windowsArm) t ∧
      Prepared .windows p s w past i off fd 132 .first (.recvfrom k off (ShellReceive.request .windows fd)) t := by
  have g := e.geometry
  have sp : u.sp = p.frame .receive .windowsArm := h.sp
  have cursor : reg u 20 + reg u 11 + reg u 10 = plus p.list off := by
    rw [h.list,h.offset,h.used,BitVec.add_assoc,h.log.position]
    rfl
  have scratch : MemoryFrame (transient .windows p) u.mem
      (u.mem.write32 (u.sp+128) 32) := by
    rw [sp]
    exact MemoryFrame.weaken (lengthWrite u.mem (lenPtr .windowsArm p)) (lenSafe (os := .windows) g)
  have broad : Frame .windows p s.mem (u.mem.write32 (u.sp+128) 32) :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken scratch (fun _ hit => .inl hit.1))
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [sp];exact alignedFrame (os := .windows) g)
  have can : u.mem.canWrite (u.sp+128) 4 = true := by
    rw [h.broad.writeable,sp]
    exact e.stackWrite (lenPtr .windowsArm p) 4 (lengthRoom g)
  let t1 := op8b0b0297 u
  have pc0 : u.pc = plus p.entry 92 := h.pc
  have ev0 : observe u (.addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 11) .LSL 0) = ⟨plus p.entry 92,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op8b0a02f7 t1
  have pc1 : t1.pc = plus p.entry 96 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 10) .LSL 0) = ⟨plus p.entry 96,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52800409 t2
  have pc2 : t2.pc = plus p.entry 100 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 9) 32 0) = ⟨plus p.entry 100,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opb90083e9 t3
  have pc3 : t3.pc = plus p.entry 104 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .W32 (.gpr 9) (.Offset .sp 128)) = ⟨plus p.entry 104,4,Operand.data .receive .windowsArm p (.frame .write 128 4)⟩ := by
    have base : t3.sp = p.frame .receive .windowsArm := sp
    simp [base,plus,observe,pc3,Operand.data,State.readReg64,MemWidth.bytes]
  let t5 := opaa1603e0 t4
  have pc4 : t4.pc = plus p.entry 108 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 108,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op910102e1 t5
  have pc5 : t5.pc = plus p.entry 112 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 64 false) = ⟨plus p.entry 112,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op52810002 t6
  have pc6 : t6.pc = plus p.entry 116 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.moveWide .W32 .MOVZ (.gpr 2) 2048 0) = ⟨plus p.entry 116,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := op52800003 t7
  have pc7 : t7.pc = plus p.entry 120 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.moveWide .W32 .MOVZ (.gpr 3) 0 0) = ⟨plus p.entry 120,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  let t9 := op910183e4 t8
  have pc8 : t8.pc = plus p.entry 124 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) = ⟨plus p.entry 124,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  let t10 := op910203e5 t9
  have pc9 : t9.pc = plus p.entry 128 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have ev9 : observe t9 (.addSubImm .W64 .ADD (.gpr 5) .sp 128 false) = ⟨plus p.entry 128,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have loc : t10.pc = plus p.entry 132 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 92 4 .none,cpu .receive .windowsArm p 96 4 .none,cpu .receive .windowsArm p 100 4 .none,cpu .receive .windowsArm p 104 4 (.frame .write 128 4),cpu .receive .windowsArm p 108 4 .none,cpu .receive .windowsArm p 112 4 .none,cpu .receive .windowsArm p 116 4 .none,cpu .receive .windowsArm p 120 4 .none,cpu .receive .windowsArm p 124 4 .none,cpu .receive .windowsArm p 128 4 .none] t10 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨23,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 23) (.gpr 20) (.gpr 11) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op8b0b0297_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨24,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 23) (.gpr 23) (.gpr 10) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b0a02f7_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨25,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 32 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52800409_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨26,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 128)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opb90083e9_eq _ t3 align can]
    refine congrStep (bodyStep (t := t4) e broad ⟨27,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opaa1603e0_eq _ t4]
    refine congrStep (bodyStep (t := t5) e broad ⟨28,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 64 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910102e1_eq _ t5]
    refine congrStep (bodyStep (t := t6) e broad ⟨29,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 2048 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [op52810002_eq _ t6]
    refine congrStep (bodyStep (t := t7) e broad ⟨30,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 3) 0 0) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [op52800003_eq _ t7]
    refine congrStep (bodyStep (t := t8) e broad ⟨31,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 4) .sp 96 false) (by rfl) pc8 h.live (by intro h;cases h) ?_) ev8
    rw [op910183e4_eq _ t8]
    refine congrStep (bodyStep (t := t9) e broad ⟨32,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 5) .sp 128 false) (by rfl) pc9 h.live (by intro h;cases h) ?_) ev9
    rw [op910203e5_eq _ t9]
    exact .nil _
  obtain ⟨fr,stored,log⟩ := afterScratch (t := t10) g h.toLoopState scratch
  have ptr : reg t10 23 = plus p.list off := cursor
  refine ⟨t10,run,⟨⟨⟨fr,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.list,h.index,log⟩,
    hit,h.handle,ptr,h.room,?_⟩⟩
  have source : (args t10).source = (buffers .windowsArm p off).input := by
    exact congrArg (fun x => x+96) sp
  have len : (args t10).addrlen = lenPtr .windowsArm p := by
    exact (congrArg (fun x => x+128) sp)
  have data : (args t10).data = plus p.list off+64 :=
    congrArg (fun x => x+64) ptr
  refine ⟨rfl,h.handle,data,rfl,rfl,rfl,source,len,?_,rfl,?_,?_,?_⟩
  · rw [len]
    change t10.mem.readSized .W32 false (p.frame .receive .windowsArm+128) = 32
    rw [← sp]
    exact lengthValue u.mem (u.sp+128)
  · rw [data];exact dataRoom g h.room
  · rw [source];exact sourceRoom g off
  · rw [len];exact lengthRoom g


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
