import Proofs.QuicShellReceiveARM64Put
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

variable {d : Datagram}

theorem publish_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (h : Payload .linux p s w past i off fd d 148 u) :
    ∃ t, Segment (engine .linux p env) p.ret u (publishPlan p off .linuxArm) t ∧
      PreparedCall .linux p s w past i off fd d t := by
  have g := e.geometry
  have room := h.room
  have lo := h.log.minimum
  have res : succeeded .linux (reg u 0) d.payload.length ∧
      Delivered .linuxArm p off d u.mem.read8 (familyWord .linux u.mem) := h.result
  have count : reg u 0 = BitVec.ofNat 64 d.payload.length := by
    exact res.1
  have size : (reg u 0+71) &&& (-8#64) = BitVec.ofNat 64 d.size := by
    rw [count];exact rounded d
  let t1 := opf9001ee0 u
  have pc0 : u.pc = plus p.entry 148 := h.pc
  let t2 := op91011c09 t1
  have pc1 : t1.pc = plus p.entry 152 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 := op927df129 t2
  have pc2 : t2.pc = plus p.entry 156 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 := opf90002e9 t3
  have pc3 : t3.pc = plus p.entry 160 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 := opd280002a t4
  have pc4 : t4.pc = plus p.entry 164 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 := opf90006ea t5
  have pc5 : t5.pc = plus p.entry 168 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 := opf9000af5 t6
  have pc6 : t6.pc = plus p.entry 172 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 := opf9400a8a t7
  have pc7 : t7.pc = plus p.entry 176 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 := op8b09014a t8
  have pc8 : t8.pc = plus p.entry 180 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 := opf9000a8a t9
  have pc9 : t9.pc = plus p.entry 184 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := op910062e1 t10
  have pc10 : t10.pc = plus p.entry 188 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  let t12 := op910183e0 t11
  have pc11 : t11.pc = plus p.entry 192 := by
    change t10.pc+4 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have base0 : reg u 23 = plus p.list off := h.ptr
  have raw37 := base0
  simp [reg,RegFile.read] at raw37
  have can37 : u.mem.canWrite (reg u 23+56) 8 = true := by
    rw [base0]
    change u.mem.canWrite (plus p.list off+BitVec.ofNat 64 56) 8 = true
    rw [plus_add]
    change u.mem.canWrite (plus p.list (off+56)) 8 = true
    rw [h.broad.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+56)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem0 : t1.mem = u.mem.write64 (plus p.list (off+56)) (BitVec.ofNat 64 d.payload.length) := by
    change u.mem.write64 (reg u 23+BitVec.ofNat 64 56) (reg u 0) = _
    rw [h.ptr,plus_add,count]
  obtain ⟨put0,fr0⟩ := writeEvent (os := .linux) (t := u) (u := t1) g (by omega) mem0
  have broad1 : Frame .linux p s.mem t1.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr0 (fun _ hit => .inr hit))
  have base3 : reg t3 23 = plus p.list off := h.ptr
  have raw40 := base3
  simp [reg,RegFile.read] at raw40
  have can40 : t3.mem.canWrite (reg t3 23+0) 8 = true := by
    rw [base3]
    simp only [show (0 : Word) = 0#64 by rfl,BitVec.add_zero]
    change t1.mem.canWrite (plus p.list off) 8 = true
    rw [broad1.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := off) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem1 : t4.mem = t1.mem.write64 (plus p.list off) (BitVec.ofNat 64 d.size) := by
    change t1.mem.write64 (reg u 23+BitVec.ofNat 64 0) ((reg u 0+71) &&& (-8#64)) = _
    rw [h.ptr,size];simp
  obtain ⟨put1,fr1⟩ := writeEvent (os := .linux) (t := t1) (u := t4) g (by omega) mem1
  have broad2 : Frame .linux p s.mem t4.mem :=
    MemoryFrame.trans broad1 (MemoryFrame.weaken fr1 (fun _ hit => .inr hit))
  have base5 : reg t5 23 = plus p.list off := h.ptr
  have raw42 := base5
  simp [reg,RegFile.read] at raw42
  have can42 : t5.mem.canWrite (reg t5 23+8) 8 = true := by
    rw [base5]
    change t5.mem.canWrite (plus p.list off+BitVec.ofNat 64 8) 8 = true
    rw [plus_add]
    change t4.mem.canWrite (plus p.list (off+8)) 8 = true
    rw [broad2.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+8)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem2 : t6.mem = t4.mem.write64 (plus p.list (off+8)) (1) := by
    change t4.mem.write64 (reg u 23+BitVec.ofNat 64 8) (1) = _
    rw [h.ptr,plus_add]
  obtain ⟨put2,fr2⟩ := writeEvent (os := .linux) (t := t4) (u := t6) g (by omega) mem2
  have broad3 : Frame .linux p s.mem t6.mem :=
    MemoryFrame.trans broad2 (MemoryFrame.weaken fr2 (fun _ hit => .inr hit))
  have base6 : reg t6 23 = plus p.list off := h.ptr
  have raw43 := base6
  simp [reg,RegFile.read] at raw43
  have can43 : t6.mem.canWrite (reg t6 23+16) 8 = true := by
    rw [base6]
    change t6.mem.canWrite (plus p.list off+BitVec.ofNat 64 16) 8 = true
    rw [plus_add]
    change t6.mem.canWrite (plus p.list (off+16)) 8 = true
    rw [broad3.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+16)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem3 : t7.mem = t6.mem.write64 (plus p.list (off+16)) (BitVec.ofNat 64 i) := by
    change t6.mem.write64 (reg u 23+BitVec.ofNat 64 16) (reg u 21) = _
    rw [h.ptr,plus_add,h.index]
  obtain ⟨put3,fr3⟩ := writeEvent (os := .linux) (t := t6) (u := t7) g (by omega) mem3
  have broad4 : Frame .linux p s.mem t7.mem :=
    MemoryFrame.trans broad3 (MemoryFrame.weaken fr3 (fun _ hit => .inr hit))
  have fields : Fields p i off d ((model .linux).reader u) ((model .linux).reader t1) ((model .linux).reader t4) ((model .linux).reader t6) ((model .linux).reader t7) :=
    ⟨put0,put1,put2,put3⟩
  have used : t7.mem.read64 (p.list+16) = BitVec.ofNat 64 (off-w.offset) :=
    Option.some.inj (fields.used h.log)
  have base7 : reg t7 20 = p.list := h.list
  have raw44 := base7
  simp [reg,RegFile.read] at raw44
  have can44 : t7.mem.canRead (reg t7 20+16) 8 = true := by
    rw [base7]
    exact broad4.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide)))
  have base9 : reg t9 20 = p.list := h.list
  have raw46 := base9
  simp [reg,RegFile.read] at raw46
  have can46 : t9.mem.canWrite (reg t9 20+16) 8 = true := by
    rw [base9]
    change t7.mem.canWrite (plus p.list 16) 8 = true
    rw [broad4.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem4 : t10.mem = t7.mem.write64 (plus p.list 16) (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size) := by
    change t7.mem.write64 (reg u 20+BitVec.ofNat 64 16) (t7.mem.read64 (reg u 20+16)+((reg u 0+71) &&& (-8#64))) = _
    rw [h.list,used,size];rfl
  obtain ⟨put4,fr4⟩ := writeEvent (os := .linux) (t := t7) (u := t10) g (by omega) mem4
  have broad5 : Frame .linux p s.mem t10.mem :=
    MemoryFrame.trans broad4 (MemoryFrame.weaken fr4 (fun _ hit => .inr hit))
  have ev0 : observe u (.str .X64 (.gpr 0) (.Offset (.gpr 23) 56)) = ⟨plus p.entry 148,4,Operand.data .receive .linuxArm p (.store (off+56) 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw37]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 9) (.gpr 0) 71 false) = ⟨plus p.entry 152,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) = ⟨plus p.entry 156,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have ev3 : observe t3 (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) = ⟨plus p.entry 160,4,Operand.data .receive .linuxArm p (.store off 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw40]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 10) 1 0) = ⟨plus p.entry 164,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have ev5 : observe t5 (.str .X64 (.gpr 10) (.Offset (.gpr 23) 8)) = ⟨plus p.entry 168,4,Operand.data .receive .linuxArm p (.store (off+8) 8)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw42]
  have ev6 : observe t6 (.str .X64 (.gpr 21) (.Offset (.gpr 23) 16)) = ⟨plus p.entry 172,4,Operand.data .receive .linuxArm p (.store (off+16) 8)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw43]
  have ev7 : observe t7 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 176,4,Operand.data .receive .linuxArm p (.part 16 8)⟩ := by
    simp [observe,pc7,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw44]
  have ev8 : observe t8 (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) = ⟨plus p.entry 180,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  have ev9 : observe t9 (.str .X64 (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 184,4,Operand.data .receive .linuxArm p (.store 16 8)⟩ := by
    simp [observe,pc9,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw46]
  have ev10 : observe t10 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) = ⟨plus p.entry 188,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have ev11 : observe t11 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 192,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc11,Operand.data]
  have loc : t12.pc = plus p.entry 196 := by
    change t11.pc+4 = _
    rw [pc11];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 148 4 (.store (off+56) 8),cpu .receive .linuxArm p 152 4 .none,cpu .receive .linuxArm p 156 4 .none,cpu .receive .linuxArm p 160 4 (.store off 8),cpu .receive .linuxArm p 164 4 .none,cpu .receive .linuxArm p 168 4 (.store (off+8) 8),cpu .receive .linuxArm p 172 4 (.store (off+16) 8),cpu .receive .linuxArm p 176 4 (.part 16 8),cpu .receive .linuxArm p 180 4 .none,cpu .receive .linuxArm p 184 4 (.store 16 8),cpu .receive .linuxArm p 188 4 .none,cpu .receive .linuxArm p 192 4 .none] t12 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨37,by decide⟩
      (.str .X64 (.gpr 0) (.Offset (.gpr 23) 56)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9001ee0_eq _ u can37]
    refine congrStep (bodyStep (t := t1) e broad1 ⟨38,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 9) (.gpr 0) 71 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op91011c09_eq _ t1]
    refine congrStep (bodyStep (t := t2) e broad1 ⟨39,by decide⟩
      (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op927df129_eq _ t2]
    refine congrStep (bodyStep (t := t3) e broad1 ⟨40,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf90002e9_eq _ t3 can40]
    refine congrStep (bodyStep (t := t4) e broad2 ⟨41,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 1 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd280002a_eq _ t4]
    refine congrStep (bodyStep (t := t5) e broad2 ⟨42,by decide⟩
      (.str .X64 (.gpr 10) (.Offset (.gpr 23) 8)) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf90006ea_eq _ t5 can42]
    refine congrStep (bodyStep (t := t6) e broad3 ⟨43,by decide⟩
      (.str .X64 (.gpr 21) (.Offset (.gpr 23) 16)) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opf9000af5_eq _ t6 can43]
    refine congrStep (bodyStep (t := t7) e broad4 ⟨44,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [opf9400a8a_eq _ t7 can44]
    refine congrStep (bodyStep (t := t8) e broad4 ⟨45,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) (by rfl) pc8 h.live (by intro h;cases h) ?_) ev8
    rw [op8b09014a_eq _ t8]
    refine congrStep (bodyStep (t := t9) e broad4 ⟨46,by decide⟩
      (.str .X64 (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc9 h.live (by intro h;cases h) ?_) ev9
    rw [opf9000a8a_eq _ t9 can46]
    refine congrStep (bodyStep (t := t10) e broad5 ⟨47,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) (by rfl) pc10 h.live (by intro h;cases h) ?_) ev10
    rw [op910062e1_eq _ t10]
    refine congrStep (bodyStep (t := t11) e broad5 ⟨48,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc11 h.live (by intro h;cases h) ?_) ev11
    rw [op910183e0_eq _ t11]
    exact .nil _
  have fr : MemoryFrame p.part.Contains u.mem t12.mem :=
    MemoryFrame.trans fr0 (MemoryFrame.trans fr1 (MemoryFrame.trans fr2 (MemoryFrame.trans fr3 fr4)))
  refine ⟨t12,run,prepareCall (os := .linux) g h fr
    ⟨broad5,Stored.event g h.stored fr,h.live,h.sp,h.x18,h.vec,h.tp⟩ loc h.ctx h.list h.index h.handle ?_ ?_
    (fields.update h.log room res.2.payload put4)⟩
  · change u.sp+96 = _
    rw [h.sp];rfl
  · change reg u 23+24 = _
    rw [h.ptr];rfl


theorem publish_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (h : Payload .macos p s w past i off fd d 140 u) :
    ∃ t, Segment (engine .macos p env) p.ret u (publishPlan p off .macosArm) t ∧
      PreparedCall .macos p s w past i off fd d t := by
  have g := e.geometry
  have room := h.room
  have lo := h.log.minimum
  have res : succeeded .macos (reg u 0) d.payload.length ∧
      Delivered .macosArm p off d u.mem.read8 (familyWord .macos u.mem) := h.result
  have count : reg u 0 = BitVec.ofNat 64 d.payload.length := by
    exact res.1
  have size : (reg u 0+71) &&& (-8#64) = BitVec.ofNat 64 d.size := by
    rw [count];exact rounded d
  let t1 := opf9001ee0 u
  have pc0 : u.pc = plus p.entry 140 := h.pc
  let t2 := op91011c09 t1
  have pc1 : t1.pc = plus p.entry 144 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 := op927df129 t2
  have pc2 : t2.pc = plus p.entry 148 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 := opf90002e9 t3
  have pc3 : t3.pc = plus p.entry 152 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 := opd280002a t4
  have pc4 : t4.pc = plus p.entry 156 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 := opf90006ea t5
  have pc5 : t5.pc = plus p.entry 160 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 := opf9000af5 t6
  have pc6 : t6.pc = plus p.entry 164 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 := opf9400a8a t7
  have pc7 : t7.pc = plus p.entry 168 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 := op8b09014a t8
  have pc8 : t8.pc = plus p.entry 172 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 := opf9000a8a t9
  have pc9 : t9.pc = plus p.entry 176 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := op910062e1 t10
  have pc10 : t10.pc = plus p.entry 180 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  let t12 := op910183e0 t11
  have pc11 : t11.pc = plus p.entry 184 := by
    change t10.pc+4 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have base0 : reg u 23 = plus p.list off := h.ptr
  have raw35 := base0
  simp [reg,RegFile.read] at raw35
  have can35 : u.mem.canWrite (reg u 23+56) 8 = true := by
    rw [base0]
    change u.mem.canWrite (plus p.list off+BitVec.ofNat 64 56) 8 = true
    rw [plus_add]
    change u.mem.canWrite (plus p.list (off+56)) 8 = true
    rw [h.broad.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+56)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem0 : t1.mem = u.mem.write64 (plus p.list (off+56)) (BitVec.ofNat 64 d.payload.length) := by
    change u.mem.write64 (reg u 23+BitVec.ofNat 64 56) (reg u 0) = _
    rw [h.ptr,plus_add,count]
  obtain ⟨put0,fr0⟩ := writeEvent (os := .macos) (t := u) (u := t1) g (by omega) mem0
  have broad1 : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr0 (fun _ hit => .inr hit))
  have base3 : reg t3 23 = plus p.list off := h.ptr
  have raw38 := base3
  simp [reg,RegFile.read] at raw38
  have can38 : t3.mem.canWrite (reg t3 23+0) 8 = true := by
    rw [base3]
    simp only [show (0 : Word) = 0#64 by rfl,BitVec.add_zero]
    change t1.mem.canWrite (plus p.list off) 8 = true
    rw [broad1.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := off) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem1 : t4.mem = t1.mem.write64 (plus p.list off) (BitVec.ofNat 64 d.size) := by
    change t1.mem.write64 (reg u 23+BitVec.ofNat 64 0) ((reg u 0+71) &&& (-8#64)) = _
    rw [h.ptr,size];simp
  obtain ⟨put1,fr1⟩ := writeEvent (os := .macos) (t := t1) (u := t4) g (by omega) mem1
  have broad2 : Frame .macos p s.mem t4.mem :=
    MemoryFrame.trans broad1 (MemoryFrame.weaken fr1 (fun _ hit => .inr hit))
  have base5 : reg t5 23 = plus p.list off := h.ptr
  have raw40 := base5
  simp [reg,RegFile.read] at raw40
  have can40 : t5.mem.canWrite (reg t5 23+8) 8 = true := by
    rw [base5]
    change t5.mem.canWrite (plus p.list off+BitVec.ofNat 64 8) 8 = true
    rw [plus_add]
    change t4.mem.canWrite (plus p.list (off+8)) 8 = true
    rw [broad2.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+8)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem2 : t6.mem = t4.mem.write64 (plus p.list (off+8)) (1) := by
    change t4.mem.write64 (reg u 23+BitVec.ofNat 64 8) (1) = _
    rw [h.ptr,plus_add]
  obtain ⟨put2,fr2⟩ := writeEvent (os := .macos) (t := t4) (u := t6) g (by omega) mem2
  have broad3 : Frame .macos p s.mem t6.mem :=
    MemoryFrame.trans broad2 (MemoryFrame.weaken fr2 (fun _ hit => .inr hit))
  have base6 : reg t6 23 = plus p.list off := h.ptr
  have raw41 := base6
  simp [reg,RegFile.read] at raw41
  have can41 : t6.mem.canWrite (reg t6 23+16) 8 = true := by
    rw [base6]
    change t6.mem.canWrite (plus p.list off+BitVec.ofNat 64 16) 8 = true
    rw [plus_add]
    change t6.mem.canWrite (plus p.list (off+16)) 8 = true
    rw [broad3.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+16)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem3 : t7.mem = t6.mem.write64 (plus p.list (off+16)) (BitVec.ofNat 64 i) := by
    change t6.mem.write64 (reg u 23+BitVec.ofNat 64 16) (reg u 21) = _
    rw [h.ptr,plus_add,h.index]
  obtain ⟨put3,fr3⟩ := writeEvent (os := .macos) (t := t6) (u := t7) g (by omega) mem3
  have broad4 : Frame .macos p s.mem t7.mem :=
    MemoryFrame.trans broad3 (MemoryFrame.weaken fr3 (fun _ hit => .inr hit))
  have fields : Fields p i off d ((model .macos).reader u) ((model .macos).reader t1) ((model .macos).reader t4) ((model .macos).reader t6) ((model .macos).reader t7) :=
    ⟨put0,put1,put2,put3⟩
  have used : t7.mem.read64 (p.list+16) = BitVec.ofNat 64 (off-w.offset) :=
    Option.some.inj (fields.used h.log)
  have base7 : reg t7 20 = p.list := h.list
  have raw42 := base7
  simp [reg,RegFile.read] at raw42
  have can42 : t7.mem.canRead (reg t7 20+16) 8 = true := by
    rw [base7]
    exact broad4.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide)))
  have base9 : reg t9 20 = p.list := h.list
  have raw44 := base9
  simp [reg,RegFile.read] at raw44
  have can44 : t9.mem.canWrite (reg t9 20+16) 8 = true := by
    rw [base9]
    change t7.mem.canWrite (plus p.list 16) 8 = true
    rw [broad4.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem4 : t10.mem = t7.mem.write64 (plus p.list 16) (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size) := by
    change t7.mem.write64 (reg u 20+BitVec.ofNat 64 16) (t7.mem.read64 (reg u 20+16)+((reg u 0+71) &&& (-8#64))) = _
    rw [h.list,used,size];rfl
  obtain ⟨put4,fr4⟩ := writeEvent (os := .macos) (t := t7) (u := t10) g (by omega) mem4
  have broad5 : Frame .macos p s.mem t10.mem :=
    MemoryFrame.trans broad4 (MemoryFrame.weaken fr4 (fun _ hit => .inr hit))
  have ev0 : observe u (.str .X64 (.gpr 0) (.Offset (.gpr 23) 56)) = ⟨plus p.entry 140,4,Operand.data .receive .macosArm p (.store (off+56) 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw35]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 9) (.gpr 0) 71 false) = ⟨plus p.entry 144,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) = ⟨plus p.entry 148,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have ev3 : observe t3 (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) = ⟨plus p.entry 152,4,Operand.data .receive .macosArm p (.store off 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw38]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 10) 1 0) = ⟨plus p.entry 156,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have ev5 : observe t5 (.str .X64 (.gpr 10) (.Offset (.gpr 23) 8)) = ⟨plus p.entry 160,4,Operand.data .receive .macosArm p (.store (off+8) 8)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw40]
  have ev6 : observe t6 (.str .X64 (.gpr 21) (.Offset (.gpr 23) 16)) = ⟨plus p.entry 164,4,Operand.data .receive .macosArm p (.store (off+16) 8)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw41]
  have ev7 : observe t7 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 168,4,Operand.data .receive .macosArm p (.part 16 8)⟩ := by
    simp [observe,pc7,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw42]
  have ev8 : observe t8 (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) = ⟨plus p.entry 172,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  have ev9 : observe t9 (.str .X64 (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 176,4,Operand.data .receive .macosArm p (.store 16 8)⟩ := by
    simp [observe,pc9,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw44]
  have ev10 : observe t10 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) = ⟨plus p.entry 180,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have ev11 : observe t11 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 184,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc11,Operand.data]
  have loc : t12.pc = plus p.entry 188 := by
    change t11.pc+4 = _
    rw [pc11];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 140 4 (.store (off+56) 8),cpu .receive .macosArm p 144 4 .none,cpu .receive .macosArm p 148 4 .none,cpu .receive .macosArm p 152 4 (.store off 8),cpu .receive .macosArm p 156 4 .none,cpu .receive .macosArm p 160 4 (.store (off+8) 8),cpu .receive .macosArm p 164 4 (.store (off+16) 8),cpu .receive .macosArm p 168 4 (.part 16 8),cpu .receive .macosArm p 172 4 .none,cpu .receive .macosArm p 176 4 (.store 16 8),cpu .receive .macosArm p 180 4 .none,cpu .receive .macosArm p 184 4 .none] t12 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨35,by decide⟩
      (.str .X64 (.gpr 0) (.Offset (.gpr 23) 56)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9001ee0_eq _ u can35]
    refine congrStep (bodyStep (t := t1) e broad1 ⟨36,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 9) (.gpr 0) 71 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op91011c09_eq _ t1]
    refine congrStep (bodyStep (t := t2) e broad1 ⟨37,by decide⟩
      (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op927df129_eq _ t2]
    refine congrStep (bodyStep (t := t3) e broad1 ⟨38,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf90002e9_eq _ t3 can38]
    refine congrStep (bodyStep (t := t4) e broad2 ⟨39,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 1 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd280002a_eq _ t4]
    refine congrStep (bodyStep (t := t5) e broad2 ⟨40,by decide⟩
      (.str .X64 (.gpr 10) (.Offset (.gpr 23) 8)) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf90006ea_eq _ t5 can40]
    refine congrStep (bodyStep (t := t6) e broad3 ⟨41,by decide⟩
      (.str .X64 (.gpr 21) (.Offset (.gpr 23) 16)) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opf9000af5_eq _ t6 can41]
    refine congrStep (bodyStep (t := t7) e broad4 ⟨42,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [opf9400a8a_eq _ t7 can42]
    refine congrStep (bodyStep (t := t8) e broad4 ⟨43,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) (by rfl) pc8 h.live (by intro h;cases h) ?_) ev8
    rw [op8b09014a_eq _ t8]
    refine congrStep (bodyStep (t := t9) e broad4 ⟨44,by decide⟩
      (.str .X64 (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc9 h.live (by intro h;cases h) ?_) ev9
    rw [opf9000a8a_eq _ t9 can44]
    refine congrStep (bodyStep (t := t10) e broad5 ⟨45,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) (by rfl) pc10 h.live (by intro h;cases h) ?_) ev10
    rw [op910062e1_eq _ t10]
    refine congrStep (bodyStep (t := t11) e broad5 ⟨46,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc11 h.live (by intro h;cases h) ?_) ev11
    rw [op910183e0_eq _ t11]
    exact .nil _
  have fr : MemoryFrame p.part.Contains u.mem t12.mem :=
    MemoryFrame.trans fr0 (MemoryFrame.trans fr1 (MemoryFrame.trans fr2 (MemoryFrame.trans fr3 fr4)))
  refine ⟨t12,run,prepareCall (os := .macos) g h fr
    ⟨broad5,Stored.event g h.stored fr,h.live,h.sp,h.x18,h.vec,h.tp⟩ loc h.ctx h.list h.index h.handle ?_ ?_
    (fields.update h.log room res.2.payload put4)⟩
  · change u.sp+96 = _
    rw [h.sp];rfl
  · change reg u 23+24 = _
    rw [h.ptr];rfl


theorem publish_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (h : Payload .windows p s w past i off fd d 144 u) :
    ∃ t, Segment (engine .windows p env) p.ret u (publishPlan p off .windowsArm) t ∧
      PreparedCall .windows p s w past i off fd d t := by
  have g := e.geometry
  have room := h.room
  have lo := h.log.minimum
  have res : succeeded .windows (reg u 0) d.payload.length ∧
      Delivered .windowsArm p off d u.mem.read8 (familyWord .windows u.mem) := h.result
  have count : ((reg u 0).setWidth 32).setWidth 64 = BitVec.ofNat 64 d.payload.length := by
    have low : (reg u 0).setWidth 32 = BitVec.ofNat 32 d.payload.length := res.1
    rw [low]
    have := d.fits
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth];omega
  have size : (((reg u 0).setWidth 32).setWidth 64+71) &&& (-8#64) = BitVec.ofNat 64 d.size := by
    rw [count];exact rounded d
  let t1 := op2a0003e0 u
  have pc0 : u.pc = plus p.entry 144 := h.pc
  let t2 := opf9001ee0 t1
  have pc1 : t1.pc = plus p.entry 148 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 := op91011c09 t2
  have pc2 : t2.pc = plus p.entry 152 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 := op927df129 t3
  have pc3 : t3.pc = plus p.entry 156 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 := opf90002e9 t4
  have pc4 : t4.pc = plus p.entry 160 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 := opd280002a t5
  have pc5 : t5.pc = plus p.entry 164 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 := opf90006ea t6
  have pc6 : t6.pc = plus p.entry 168 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 := opf9000af5 t7
  have pc7 : t7.pc = plus p.entry 172 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 := opf9400a8a t8
  have pc8 : t8.pc = plus p.entry 176 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 := op8b09014a t9
  have pc9 : t9.pc = plus p.entry 180 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := opf9000a8a t10
  have pc10 : t10.pc = plus p.entry 184 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  let t12 := op910062e1 t11
  have pc11 : t11.pc = plus p.entry 188 := by
    change t10.pc+4 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  let t13 := op910183e0 t12
  have pc12 : t12.pc = plus p.entry 192 := by
    change t11.pc+4 = _
    rw [pc11];simp [plus, BitVec.add_assoc]
  have base1 : reg t1 23 = plus p.list off := h.ptr
  have raw37 := base1
  simp [reg,RegFile.read] at raw37
  have can37 : t1.mem.canWrite (reg t1 23+56) 8 = true := by
    rw [base1]
    change t1.mem.canWrite (plus p.list off+BitVec.ofNat 64 56) 8 = true
    rw [plus_add]
    change u.mem.canWrite (plus p.list (off+56)) 8 = true
    rw [h.broad.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+56)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem0 : t2.mem = u.mem.write64 (plus p.list (off+56)) (BitVec.ofNat 64 d.payload.length) := by
    change u.mem.write64 (reg u 23+BitVec.ofNat 64 56) (((reg u 0).setWidth 32).setWidth 64) = _
    rw [h.ptr,plus_add,count]
  obtain ⟨put0,fr0⟩ := writeEvent (os := .windows) (t := u) (u := t2) g (by omega) mem0
  have broad1 : Frame .windows p s.mem t2.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr0 (fun _ hit => .inr hit))
  have base4 : reg t4 23 = plus p.list off := h.ptr
  have raw40 := base4
  simp [reg,RegFile.read] at raw40
  have can40 : t4.mem.canWrite (reg t4 23+0) 8 = true := by
    rw [base4]
    simp only [show (0 : Word) = 0#64 by rfl,BitVec.add_zero]
    change t2.mem.canWrite (plus p.list off) 8 = true
    rw [broad1.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := off) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem1 : t5.mem = t2.mem.write64 (plus p.list off) (BitVec.ofNat 64 d.size) := by
    change t2.mem.write64 (reg u 23+BitVec.ofNat 64 0) ((((reg u 0).setWidth 32).setWidth 64+71) &&& (-8#64)) = _
    rw [h.ptr,size];simp
  obtain ⟨put1,fr1⟩ := writeEvent (os := .windows) (t := t2) (u := t5) g (by omega) mem1
  have broad2 : Frame .windows p s.mem t5.mem :=
    MemoryFrame.trans broad1 (MemoryFrame.weaken fr1 (fun _ hit => .inr hit))
  have base6 : reg t6 23 = plus p.list off := h.ptr
  have raw42 := base6
  simp [reg,RegFile.read] at raw42
  have can42 : t6.mem.canWrite (reg t6 23+8) 8 = true := by
    rw [base6]
    change t6.mem.canWrite (plus p.list off+BitVec.ofNat 64 8) 8 = true
    rw [plus_add]
    change t5.mem.canWrite (plus p.list (off+8)) 8 = true
    rw [broad2.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+8)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem2 : t7.mem = t5.mem.write64 (plus p.list (off+8)) (1) := by
    change t5.mem.write64 (reg u 23+BitVec.ofNat 64 8) (1) = _
    rw [h.ptr,plus_add]
  obtain ⟨put2,fr2⟩ := writeEvent (os := .windows) (t := t5) (u := t7) g (by omega) mem2
  have broad3 : Frame .windows p s.mem t7.mem :=
    MemoryFrame.trans broad2 (MemoryFrame.weaken fr2 (fun _ hit => .inr hit))
  have base7 : reg t7 23 = plus p.list off := h.ptr
  have raw43 := base7
  simp [reg,RegFile.read] at raw43
  have can43 : t7.mem.canWrite (reg t7 23+16) 8 = true := by
    rw [base7]
    change t7.mem.canWrite (plus p.list off+BitVec.ofNat 64 16) 8 = true
    rw [plus_add]
    change t7.mem.canWrite (plus p.list (off+16)) 8 = true
    rw [broad3.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := (off+16)) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem3 : t8.mem = t7.mem.write64 (plus p.list (off+16)) (BitVec.ofNat 64 i) := by
    change t7.mem.write64 (reg u 23+BitVec.ofNat 64 16) (reg u 21) = _
    rw [h.ptr,plus_add,h.index]
  obtain ⟨put3,fr3⟩ := writeEvent (os := .windows) (t := t7) (u := t8) g (by omega) mem3
  have broad4 : Frame .windows p s.mem t8.mem :=
    MemoryFrame.trans broad3 (MemoryFrame.weaken fr3 (fun _ hit => .inr hit))
  have fields : Fields p i off d ((model .windows).reader u) ((model .windows).reader t2) ((model .windows).reader t5) ((model .windows).reader t7) ((model .windows).reader t8) :=
    ⟨put0,put1,put2,put3⟩
  have used : t8.mem.read64 (p.list+16) = BitVec.ofNat 64 (off-w.offset) :=
    Option.some.inj (fields.used h.log)
  have base8 : reg t8 20 = p.list := h.list
  have raw44 := base8
  simp [reg,RegFile.read] at raw44
  have can44 : t8.mem.canRead (reg t8 20+16) 8 = true := by
    rw [base8]
    exact broad4.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide)))
  have base10 : reg t10 20 = p.list := h.list
  have raw46 := base10
  simp [reg,RegFile.read] at raw46
  have can46 : t10.mem.canWrite (reg t10 20+16) 8 = true := by
    rw [base10]
    change t8.mem.canWrite (plus p.list 16) 8 = true
    rw [broad4.writeable]
    exact e.listWrite _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change _ ≤ p.extent;omega) (by decide))
  have mem4 : t11.mem = t8.mem.write64 (plus p.list 16) (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size) := by
    change t8.mem.write64 (reg u 20+BitVec.ofNat 64 16) (t8.mem.read64 (reg u 20+16)+((((reg u 0).setWidth 32).setWidth 64+71) &&& (-8#64))) = _
    rw [h.list,used,size];rfl
  obtain ⟨put4,fr4⟩ := writeEvent (os := .windows) (t := t8) (u := t11) g (by omega) mem4
  have broad5 : Frame .windows p s.mem t11.mem :=
    MemoryFrame.trans broad4 (MemoryFrame.weaken fr4 (fun _ hit => .inr hit))
  have ev0 : observe u (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 144,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have ev1 : observe t1 (.str .X64 (.gpr 0) (.Offset (.gpr 23) 56)) = ⟨plus p.entry 148,4,Operand.data .receive .windowsArm p (.store (off+56) 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw37]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 9) (.gpr 0) 71 false) = ⟨plus p.entry 152,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have ev3 : observe t3 (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) = ⟨plus p.entry 156,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have ev4 : observe t4 (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) = ⟨plus p.entry 160,4,Operand.data .receive .windowsArm p (.store off 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw40]
  have ev5 : observe t5 (.moveWide .W64 .MOVZ (.gpr 10) 1 0) = ⟨plus p.entry 164,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have ev6 : observe t6 (.str .X64 (.gpr 10) (.Offset (.gpr 23) 8)) = ⟨plus p.entry 168,4,Operand.data .receive .windowsArm p (.store (off+8) 8)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw42]
  have ev7 : observe t7 (.str .X64 (.gpr 21) (.Offset (.gpr 23) 16)) = ⟨plus p.entry 172,4,Operand.data .receive .windowsArm p (.store (off+16) 8)⟩ := by
    simp [observe,pc7,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw43]
  have ev8 : observe t8 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 176,4,Operand.data .receive .windowsArm p (.part 16 8)⟩ := by
    simp [observe,pc8,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw44]
  have ev9 : observe t9 (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) = ⟨plus p.entry 180,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have ev10 : observe t10 (.str .X64 (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 184,4,Operand.data .receive .windowsArm p (.store 16 8)⟩ := by
    simp [observe,pc10,Operand.data,State.readReg64,MemWidth.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,RegFile.read,raw46]
  have ev11 : observe t11 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) = ⟨plus p.entry 188,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc11,Operand.data]
  have ev12 : observe t12 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 192,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc12,Operand.data]
  have loc : t13.pc = plus p.entry 196 := by
    change t12.pc+4 = _
    rw [pc12];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 144 4 .none,cpu .receive .windowsArm p 148 4 (.store (off+56) 8),cpu .receive .windowsArm p 152 4 .none,cpu .receive .windowsArm p 156 4 .none,cpu .receive .windowsArm p 160 4 (.store off 8),cpu .receive .windowsArm p 164 4 .none,cpu .receive .windowsArm p 168 4 (.store (off+8) 8),cpu .receive .windowsArm p 172 4 (.store (off+16) 8),cpu .receive .windowsArm p 176 4 (.part 16 8),cpu .receive .windowsArm p 180 4 .none,cpu .receive .windowsArm p 184 4 (.store 16 8),cpu .receive .windowsArm p 188 4 .none,cpu .receive .windowsArm p 192 4 .none] t13 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨36,by decide⟩
      (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op2a0003e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨37,by decide⟩
      (.str .X64 (.gpr 0) (.Offset (.gpr 23) 56)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9001ee0_eq _ t1 can37]
    refine congrStep (bodyStep (t := t2) e broad1 ⟨38,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 9) (.gpr 0) 71 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op91011c09_eq _ t2]
    refine congrStep (bodyStep (t := t3) e broad1 ⟨39,by decide⟩
      (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op927df129_eq _ t3]
    refine congrStep (bodyStep (t := t4) e broad1 ⟨40,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf90002e9_eq _ t4 can40]
    refine congrStep (bodyStep (t := t5) e broad2 ⟨41,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 1 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opd280002a_eq _ t5]
    refine congrStep (bodyStep (t := t6) e broad2 ⟨42,by decide⟩
      (.str .X64 (.gpr 10) (.Offset (.gpr 23) 8)) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opf90006ea_eq _ t6 can42]
    refine congrStep (bodyStep (t := t7) e broad3 ⟨43,by decide⟩
      (.str .X64 (.gpr 21) (.Offset (.gpr 23) 16)) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [opf9000af5_eq _ t7 can43]
    refine congrStep (bodyStep (t := t8) e broad4 ⟨44,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc8 h.live (by intro h;cases h) ?_) ev8
    rw [opf9400a8a_eq _ t8 can44]
    refine congrStep (bodyStep (t := t9) e broad4 ⟨45,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0) (by rfl) pc9 h.live (by intro h;cases h) ?_) ev9
    rw [op8b09014a_eq _ t9]
    refine congrStep (bodyStep (t := t10) e broad4 ⟨46,by decide⟩
      (.str .X64 (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc10 h.live (by intro h;cases h) ?_) ev10
    rw [opf9000a8a_eq _ t10 can46]
    refine congrStep (bodyStep (t := t11) e broad5 ⟨47,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 23) 24 false) (by rfl) pc11 h.live (by intro h;cases h) ?_) ev11
    rw [op910062e1_eq _ t11]
    refine congrStep (bodyStep (t := t12) e broad5 ⟨48,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc12 h.live (by intro h;cases h) ?_) ev12
    rw [op910183e0_eq _ t12]
    exact .nil _
  have fr : MemoryFrame p.part.Contains u.mem t13.mem :=
    MemoryFrame.trans fr0 (MemoryFrame.trans fr1 (MemoryFrame.trans fr2 (MemoryFrame.trans fr3 fr4)))
  refine ⟨t13,run,prepareCall (os := .windows) g h fr
    ⟨broad5,Stored.event g h.stored fr,h.live,h.sp,h.x18,h.vec,h.tp⟩ loc h.ctx h.list h.index h.handle ?_ ?_
    (fields.update h.log room res.2.payload put4)⟩
  · change u.sp+96 = _
    rw [h.sp];rfl
  · change reg u 23+24 = _
    rw [h.ptr];rfl


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
