import Proofs.QuicShellReceiveARM64Branches
import Proofs.QuicShellReceiveCapacity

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

theorem subCc (a b : Word) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2) = _
  rw [subCs];apply Bool.eq_iff_iff.mpr;simp

structure Space (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : State) : Prop
    extends LoopState os p s w past i off 92 t where
  handle : reg t 22 = fd
  room : off+2112 ≤ p.extent
  offset : reg t 11 = BitVec.ofNat 64 w.offset
  used : reg t 10 = BitVec.ofNat 64 (off-w.offset)

theorem full_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (h : Selected .linux p s w past i off fd u)
    (fit : ¬ off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .linux p env) p.ret u (roomPlan p .linuxArm) t ∧
      LoopState .linux p s w past i off 212 t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 0) (w := 8)
      (by change 0+8 ≤ p.extent;omega) (by decide)))
  have used : u.mem.read64 (reg u 20+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have can1 : u.mem.canRead (reg u 20+16) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change 16+8 ≤ p.extent;omega) (by decide)))
  have skip : u.mem.read64 (reg u 20+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  have can2 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8)
      (by change 8+8 ≤ p.extent;omega) (by decide)))
  simp [reg, RegFile.read] at list
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 64 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 64,4,Operand.data .receive .linuxArm p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read]
  let t2 := opf9400a8a t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 68,4,Operand.data .receive .linuxArm p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,RegFile.write]
  let t3 := opf940068b t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) = ⟨plus p.entry 72,4,Operand.data .receive .linuxArm p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,t2,opf9400a8a,RegFile.write]
  let t4 := opcb0b0129 t3
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) = ⟨plus p.entry 76,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opcb0a0129 t4
  have pc4 : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opf121013f t5
  have pc5 : t5.pc = plus p.entry 84 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) = ⟨plus p.entry 84,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 88 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 64 4 (.part 0 8),cpu .receive .linuxArm p 68 4 (.part 16 8),cpu .receive .linuxArm p 72 4 (.part 8 8),cpu .receive .linuxArm p 76 4 .none,cpu .receive .linuxArm p 80 4 .none,cpu .receive .linuxArm p 84 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u can0]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9400a8a_eq _ t1 can1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940068b_eq _ t2 can2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨19,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opcb0b0129_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨20,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opcb0a0129_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨21,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf121013f_eq _ t5]
    exact .nil _
  have test : ConditionHolds .CC t6.pstate = true := by
    change ConditionHolds .CC (AddWithCarry64 (u.mem.read64 (reg u 20+0) - u.mem.read64 (reg u 20+8) - u.mem.read64 (reg u 20+16)) (~~~(2112#64)) true).2 = true
    rw [subCc,cap,skip,used,BitVec.sub_sub,h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t6 with pc := plus p.entry 212}
  have moved : op540003e3 t6 = jump := by
    unfold op540003e3
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t6 [cpu .receive .linuxArm p 88 4 .none] jump := by
    have ev : observe t6 (.bCond .CC 124) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨22,by decide⟩
      (.bCond .CC 124) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540003e3_eq _ t6,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem space_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (h : Selected .linux p s w past i off fd u)
    (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .linux p env) p.ret u (roomPlan p .linuxArm) t ∧
      Space .linux p s w past i off fd t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 0) (w := 8)
      (by change 0+8 ≤ p.extent;omega) (by decide)))
  have used : u.mem.read64 (reg u 20+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have can1 : u.mem.canRead (reg u 20+16) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change 16+8 ≤ p.extent;omega) (by decide)))
  have skip : u.mem.read64 (reg u 20+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  have can2 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8)
      (by change 8+8 ≤ p.extent;omega) (by decide)))
  simp [reg, RegFile.read] at list
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 64 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 64,4,Operand.data .receive .linuxArm p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read]
  let t2 := opf9400a8a t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 68,4,Operand.data .receive .linuxArm p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,RegFile.write]
  let t3 := opf940068b t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) = ⟨plus p.entry 72,4,Operand.data .receive .linuxArm p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,t2,opf9400a8a,RegFile.write]
  let t4 := opcb0b0129 t3
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) = ⟨plus p.entry 76,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opcb0a0129 t4
  have pc4 : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opf121013f t5
  have pc5 : t5.pc = plus p.entry 84 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) = ⟨plus p.entry 84,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 88 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxArm p 64 4 (.part 0 8),cpu .receive .linuxArm p 68 4 (.part 16 8),cpu .receive .linuxArm p 72 4 (.part 8 8),cpu .receive .linuxArm p 76 4 .none,cpu .receive .linuxArm p 80 4 .none,cpu .receive .linuxArm p 84 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u can0]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9400a8a_eq _ t1 can1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940068b_eq _ t2 can2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨19,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opcb0b0129_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨20,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opcb0a0129_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨21,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf121013f_eq _ t5]
    exact .nil _
  have test : ConditionHolds .CC t6.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (u.mem.read64 (reg u 20+0) - u.mem.read64 (reg u 20+8) - u.mem.read64 (reg u 20+16)) (~~~(2112#64)) true).2 = false
    rw [subCc,cap,skip,used,BitVec.sub_sub,h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t6 with pc := plus p.entry 92}
  have moved : op540003e3 t6 = jump := by
    unfold op540003e3
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t6 [cpu .receive .linuxArm p 88 4 .none] jump := by
    have ev : observe t6 (.bCond .CC 124) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨22,by decide⟩
      (.bCond .CC 124) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540003e3_eq _ t6,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩,h.handle,fit,skip,used⟩⟩


theorem full_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (h : Selected .macos p s w past i off fd u)
    (fit : ¬ off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .macos p env) p.ret u (roomPlan p .macosArm) t ∧
      LoopState .macos p s w past i off 204 t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 0) (w := 8)
      (by change 0+8 ≤ p.extent;omega) (by decide)))
  have used : u.mem.read64 (reg u 20+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have can1 : u.mem.canRead (reg u 20+16) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change 16+8 ≤ p.extent;omega) (by decide)))
  have skip : u.mem.read64 (reg u 20+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  have can2 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8)
      (by change 8+8 ≤ p.extent;omega) (by decide)))
  simp [reg, RegFile.read] at list
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 64 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 64,4,Operand.data .receive .macosArm p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read]
  let t2 := opf9400a8a t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 68,4,Operand.data .receive .macosArm p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,RegFile.write]
  let t3 := opf940068b t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) = ⟨plus p.entry 72,4,Operand.data .receive .macosArm p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,t2,opf9400a8a,RegFile.write]
  let t4 := opcb0b0129 t3
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) = ⟨plus p.entry 76,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opcb0a0129 t4
  have pc4 : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opf121013f t5
  have pc5 : t5.pc = plus p.entry 84 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) = ⟨plus p.entry 84,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 88 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 64 4 (.part 0 8),cpu .receive .macosArm p 68 4 (.part 16 8),cpu .receive .macosArm p 72 4 (.part 8 8),cpu .receive .macosArm p 76 4 .none,cpu .receive .macosArm p 80 4 .none,cpu .receive .macosArm p 84 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u can0]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9400a8a_eq _ t1 can1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940068b_eq _ t2 can2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨19,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opcb0b0129_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨20,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opcb0a0129_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨21,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf121013f_eq _ t5]
    exact .nil _
  have test : ConditionHolds .CC t6.pstate = true := by
    change ConditionHolds .CC (AddWithCarry64 (u.mem.read64 (reg u 20+0) - u.mem.read64 (reg u 20+8) - u.mem.read64 (reg u 20+16)) (~~~(2112#64)) true).2 = true
    rw [subCc,cap,skip,used,BitVec.sub_sub,h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t6 with pc := plus p.entry 204}
  have moved : op540003a3 t6 = jump := by
    unfold op540003a3
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t6 [cpu .receive .macosArm p 88 4 .none] jump := by
    have ev : observe t6 (.bCond .CC 116) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨22,by decide⟩
      (.bCond .CC 116) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540003a3_eq _ t6,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem space_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s)
    (h : Selected .macos p s w past i off fd u)
    (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .macos p env) p.ret u (roomPlan p .macosArm) t ∧
      Space .macos p s w past i off fd t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 0) (w := 8)
      (by change 0+8 ≤ p.extent;omega) (by decide)))
  have used : u.mem.read64 (reg u 20+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have can1 : u.mem.canRead (reg u 20+16) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change 16+8 ≤ p.extent;omega) (by decide)))
  have skip : u.mem.read64 (reg u 20+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  have can2 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8)
      (by change 8+8 ≤ p.extent;omega) (by decide)))
  simp [reg, RegFile.read] at list
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 64 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 64,4,Operand.data .receive .macosArm p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read]
  let t2 := opf9400a8a t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 68,4,Operand.data .receive .macosArm p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,RegFile.write]
  let t3 := opf940068b t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) = ⟨plus p.entry 72,4,Operand.data .receive .macosArm p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,t2,opf9400a8a,RegFile.write]
  let t4 := opcb0b0129 t3
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) = ⟨plus p.entry 76,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opcb0a0129 t4
  have pc4 : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opf121013f t5
  have pc5 : t5.pc = plus p.entry 84 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) = ⟨plus p.entry 84,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 88 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosArm p 64 4 (.part 0 8),cpu .receive .macosArm p 68 4 (.part 16 8),cpu .receive .macosArm p 72 4 (.part 8 8),cpu .receive .macosArm p 76 4 .none,cpu .receive .macosArm p 80 4 .none,cpu .receive .macosArm p 84 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u can0]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9400a8a_eq _ t1 can1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940068b_eq _ t2 can2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨19,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opcb0b0129_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨20,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opcb0a0129_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨21,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf121013f_eq _ t5]
    exact .nil _
  have test : ConditionHolds .CC t6.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (u.mem.read64 (reg u 20+0) - u.mem.read64 (reg u 20+8) - u.mem.read64 (reg u 20+16)) (~~~(2112#64)) true).2 = false
    rw [subCc,cap,skip,used,BitVec.sub_sub,h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t6 with pc := plus p.entry 92}
  have moved : op540003a3 t6 = jump := by
    unfold op540003a3
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t6 [cpu .receive .macosArm p 88 4 .none] jump := by
    have ev : observe t6 (.bCond .CC 116) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨22,by decide⟩
      (.bCond .CC 116) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540003a3_eq _ t6,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩,h.handle,fit,skip,used⟩⟩


theorem full_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (h : Selected .windows p s w past i off fd u)
    (fit : ¬ off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .windows p env) p.ret u (roomPlan p .windowsArm) t ∧
      LoopState .windows p s w past i off 212 t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 0) (w := 8)
      (by change 0+8 ≤ p.extent;omega) (by decide)))
  have used : u.mem.read64 (reg u 20+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have can1 : u.mem.canRead (reg u 20+16) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change 16+8 ≤ p.extent;omega) (by decide)))
  have skip : u.mem.read64 (reg u 20+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  have can2 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8)
      (by change 8+8 ≤ p.extent;omega) (by decide)))
  simp [reg, RegFile.read] at list
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 64 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 64,4,Operand.data .receive .windowsArm p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read]
  let t2 := opf9400a8a t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 68,4,Operand.data .receive .windowsArm p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,RegFile.write]
  let t3 := opf940068b t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) = ⟨plus p.entry 72,4,Operand.data .receive .windowsArm p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,t2,opf9400a8a,RegFile.write]
  let t4 := opcb0b0129 t3
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) = ⟨plus p.entry 76,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opcb0a0129 t4
  have pc4 : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opf121013f t5
  have pc5 : t5.pc = plus p.entry 84 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) = ⟨plus p.entry 84,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 88 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 64 4 (.part 0 8),cpu .receive .windowsArm p 68 4 (.part 16 8),cpu .receive .windowsArm p 72 4 (.part 8 8),cpu .receive .windowsArm p 76 4 .none,cpu .receive .windowsArm p 80 4 .none,cpu .receive .windowsArm p 84 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u can0]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9400a8a_eq _ t1 can1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940068b_eq _ t2 can2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨19,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opcb0b0129_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨20,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opcb0a0129_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨21,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf121013f_eq _ t5]
    exact .nil _
  have test : ConditionHolds .CC t6.pstate = true := by
    change ConditionHolds .CC (AddWithCarry64 (u.mem.read64 (reg u 20+0) - u.mem.read64 (reg u 20+8) - u.mem.read64 (reg u 20+16)) (~~~(2112#64)) true).2 = true
    rw [subCc,cap,skip,used,BitVec.sub_sub,h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t6 with pc := plus p.entry 212}
  have moved : op540003e3 t6 = jump := by
    unfold op540003e3
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t6 [cpu .receive .windowsArm p 88 4 .none] jump := by
    have ev : observe t6 (.bCond .CC 124) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨22,by decide⟩
      (.bCond .CC 124) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540003e3_eq _ t6,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem space_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s)
    (h : Selected .windows p s w past i off fd u)
    (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .windows p env) p.ret u (roomPlan p .windowsArm) t ∧
      Space .windows p s w past i off fd t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.read64 (reg u 20+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have can0 : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 0) (w := 8)
      (by change 0+8 ≤ p.extent;omega) (by decide)))
  have used : u.mem.read64 (reg u 20+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have can1 : u.mem.canRead (reg u 20+16) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8)
      (by change 16+8 ≤ p.extent;omega) (by decide)))
  have skip : u.mem.read64 (reg u 20+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  have can2 : u.mem.canRead (reg u 20+8) 8 = true := by
    rw [list]
    exact h.broad.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8)
      (by change 8+8 ≤ p.extent;omega) (by decide)))
  simp [reg, RegFile.read] at list
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 64 := h.pc
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 64,4,Operand.data .receive .windowsArm p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read]
  let t2 := opf9400a8a t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) = ⟨plus p.entry 68,4,Operand.data .receive .windowsArm p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,RegFile.write]
  let t3 := opf940068b t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) = ⟨plus p.entry 72,4,Operand.data .receive .windowsArm p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,list,pc0,BitVec.add_assoc,RegFile.read,t1,opf9400289,t2,opf9400a8a,RegFile.write]
  let t4 := opcb0b0129 t3
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) = ⟨plus p.entry 76,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opcb0a0129 t4
  have pc4 : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opf121013f t5
  have pc5 : t5.pc = plus p.entry 84 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) = ⟨plus p.entry 84,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 88 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsArm p 64 4 (.part 0 8),cpu .receive .windowsArm p 68 4 (.part 16 8),cpu .receive .windowsArm p 72 4 (.part 8 8),cpu .receive .windowsArm p 76 4 .none,cpu .receive .windowsArm p 80 4 .none,cpu .receive .windowsArm p 84 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u can0]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 16)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9400a8a_eq _ t1 can1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 20) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940068b_eq _ t2 can2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨19,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opcb0b0129_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨20,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opcb0a0129_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨21,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2112 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opf121013f_eq _ t5]
    exact .nil _
  have test : ConditionHolds .CC t6.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (u.mem.read64 (reg u 20+0) - u.mem.read64 (reg u 20+8) - u.mem.read64 (reg u 20+16)) (~~~(2112#64)) true).2 = false
    rw [subCc,cap,skip,used,BitVec.sub_sub,h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : State := {t6 with pc := plus p.entry 92}
  have moved : op540003e3 t6 = jump := by
    unfold op540003e3
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t6 [cpu .receive .windowsArm p 88 4 .none] jump := by
    have ev : observe t6 (.bCond .CC 124) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨22,by decide⟩
      (.bCond .CC 124) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op540003e3_eq _ t6,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.list,h.index,h.log⟩,h.handle,fit,skip,used⟩⟩


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
