import Proofs.QuicShellFcntlARM64Native

namespace Quic.ShellFcntl.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .macosArm} {p : Key} {s t u : State} {es : List Event}

def entryState (s : State) : State :=
  op11 (op10 (op9 (op8 (op7 (op6 (op5 (op4 (op3 (op2 (op1 (op0 s)))))))))))


theorem reach (e : Loaded l p s) :
    Segment (engine p) p s (leadPlan p .arm) (entryState s) ∧
    (entryState s).pc = p.api ∧ Native p (entryState s) ∧
    args (entryState s) = requestAt p s ∧ Frame p s.mem (entryState s).mem := by
  let f := p.frame .arm
  have g := e.geometry
  obtain ⟨r0,r8,r16⟩ := inputRooms g
  let t1 := op0 s
  let t2 := op1 t1
  let t3 := op2 t2
  let t4 := op3 t3
  let t5 := op4 t4
  let t6 := op5 t5
  let t7 := op6 t6
  let t8 := op7 t7
  let t9 := op8 t8
  let t10 := op9 t9
  let t11 := op10 t10
  let t12 := op11 t11
  have dest : plus p.entry 32 + 34348 = p.stub := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x100013f70#64+l.slide)+32 + 34348 = 0x10001c5bc#64+l.slide
    bv_omega
  have fm1 : Before p s.mem t1.mem := pushed e
  obtain ⟨lo,hi⟩ := spillRooms g
  have ga := Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [e.sp];exact g.align)
  have w1 := e.stackWrite _ _ lo
  have w2 := e.stackWrite _ _ hi
  rw [← e.sp] at w1 w2
  have frameSp3 : t3.sp = f := by
    change s.sp-16-16 = p.sp-32
    rw [e.sp];bv_omega
  have frameSp7 : t7.sp = f := frameSp3
  have align := Quic.StreamAdvance.ARM64.spAligned_of_mod t3
    (by rw [frameSp3];exact alignedFrame g)
  have w3 : t3.mem.canWrite (t3.sp+8) 8 = true := by
    rw [frameSp3,MemoryFrame.writeable (show Before p s.mem t3.mem from fm1)]
    exact e.stackWrite _ _ (g.room 8 8 (by decide) (by decide))
  have fm4 : Before p s.mem t4.mem := by
    change Before p s.mem (t3.mem.write64 (t3.sp+8) (reg t3 1))
    rw [frameSp3]
    exact fm1.trans (MemoryFrame.word _ _ _ fun _ h =>
      offset_in g.stackValid (g.room 8 8 (by decide) (by decide)) h)
  have room : inside (p.stack .arm) f 8 := by
    simpa [plus] using g.room 0 8 (by decide) (by decide)
  have w7 : t7.mem.canWrite t7.sp 8 = true := by
    rw [frameSp7,MemoryFrame.writeable (show Before p s.mem t7.mem from fm4)]
    exact e.stackWrite _ _ room
  have fm : Before p s.mem t8.mem := by
    change Before p s.mem (t7.mem.write64 t7.sp (reg t7 2))
    rw [frameSp7]
    exact fm4.trans (MemoryFrame.word _ _ _ fun _ h => offset_in g.stackValid room h)
  have input4 : t4.regs.read 0#5 = p.input := e.inputs.1
  have rd4 : t4.mem.canRead (reg t4 0+16) 8 = true := by
    rw [show reg t4 0 = p.input from input4]
    exact fm4.readable _ _ (e.inputs.2.2.1 _ r16)
  have arg4 : t4.mem.read64 (reg t4 0+16) = s.mem.read64 (p.input+16) := by
    rw [show reg t4 0 = p.input from input4]
    exact readInput (t := t4) e (loosen fm4) _ r16
  have input5 : t5.regs.read 0#5 = p.input := e.inputs.1
  have rd5 : t5.mem.canRead (reg t5 0+8) 8 = true := by
    rw [show reg t5 0 = p.input from input5]
    exact fm4.readable _ _ (e.inputs.2.2.1 _ r8)
  have arg5 : t5.mem.read64 (reg t5 0+8) = s.mem.read64 (p.input+8) := by
    rw [show reg t5 0 = p.input from input5]
    exact readInput (t := t5) e (loosen fm4) _ r8
  have input6 : t6.regs.read 0#5 = p.input := e.inputs.1
  have rd6 : t6.mem.canRead (reg t6 0) 8 = true := by
    rw [show reg t6 0 = p.input from input6]
    exact fm4.readable _ _ (e.inputs.2.2.1 _ r0)
  have arg6 : t6.mem.read64 (reg t6 0) = s.mem.read64 (p.input) := by
    rw [show reg t6 0 = p.input from input6]
    exact readInput (t := t6) e (loosen fm4) _ r0
  have actual : args t12 = requestAt p s := by
    change Request.mk (t6.mem.read64 (reg t6 0)) (t5.mem.read64 (reg t5 0+8))
      ((t7.mem.write64 t7.sp (t4.mem.read64 (reg t4 0+16))).read64 t7.sp) = _
    rw [Quic.StreamCredit.ARM64.read64_write64,arg4,arg5,arg6];rfl
  have link : reg t12 30 = plus p.entry 36 := by
    change s.pc+4+4+4+4+4+4+4+4+4 = p.entry+36
    rw [e.pc];bv_omega
  have native : Native p t12 :=
    ⟨e.live,frameSp3,by change t3.sp.toNat % 16 = 0;rw [frameSp3];exact alignedFrame g,link,
      fm.readable _ _ (e.stackRead _ _ (by change inside (p.stack .arm) t3.sp 8;rw [frameSp3];exact room))⟩
  have pc0 : s.pc = plus p.entry 0 := by
    simpa [plus] using e.pc
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) = ⟨plus p.entry 0,4,[(.write,p.sp - 16,16)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc0,BitVec.sub_eq_add_neg,e.sp]
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .SUB .sp .sp 16 false) = ⟨plus p.entry 8,4,[]⟩ := by
    simp only [observe,pc2]
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .X64 (.gpr 1) (.Offset .sp 8)) = ⟨plus p.entry 12,4,[(.write,f+8,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc3,BitVec.sub_eq_add_neg,frameSp3]
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 16)) = ⟨plus p.entry 16,4,[(.read,p.input+16,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc4,BitVec.sub_eq_add_neg,input4]
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 0) 8)) = ⟨plus p.entry 20,4,[(.read,p.input+8,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc5,BitVec.sub_eq_add_neg,input5]
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0)) = ⟨plus p.entry 24,4,[(.read,p.input,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc6,BitVec.sub_eq_add_neg,input6]
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.str .X64 (.gpr 2) (.Offset .sp 0)) = ⟨plus p.entry 28,4,[(.write,f,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc7,BitVec.sub_eq_add_neg,frameSp7]
  have pc8 : t8.pc = plus p.entry 32 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.bl 34348) = ⟨plus p.entry 32,4,[]⟩ := by
    simp only [observe,pc8]
  have pc9 : t9.pc = p.stub := by
    change t8.pc + 34348 = _
    rw [pc8];exact dest
  have ev9 : observe t9 (.adr true (.gpr 16) 49152) = ⟨plus p.stub 0,4,[]⟩ := by
    simp only [observe,pc9];simp [plus]
  have pc10 : t10.pc = plus p.stub 4 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have slot : reg t10 16 + 168 = p.slot := by
    change (t9.pc &&& 0xfffffffffffff000#64)+49152+168 = _
    rw [pc9];exact thunkAddress e
  have slotRead : t10.mem.canRead (reg t10 16 + 168) 8 = true := by
    rw [slot];exact fm.readable _ _ e.slot
  have api : t12.pc = p.api := by
    change t10.mem.read64 (reg t10 16 + 168) = _
    rw [slot];exact e.slotValue (t := t10) fm
  refine ⟨?_,api,native,actual,loosen fm⟩
  have ev10 : observe t10 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 168)) = ⟨plus p.stub 4,4,[(.read,p.slot,8)]⟩ := by
    change (⟨t10.pc,4,[(.read,reg t10 16+168,8)]⟩ : Event) = _
    rw [pc10,slot]
  have pc11 : t11.pc = plus p.stub 8 := by
    change t10.pc+4 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have ev11 : observe t11 (.br (.gpr 16)) = ⟨plus p.stub 8,4,[]⟩ := by
    simp only [observe,pc11]
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.refl _ _) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) (by rfl) pc0 e.live ?_) ev0
  rw [op0_eq _ s ga w1 w2]
  refine congrStep (bodyStep (t := t1) e (loosen fm1) ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live ?_) ev1
  rw [op1_eq _ t1]
  refine congrStep (bodyStep (t := t2) e (loosen fm1) ⟨2,by decide⟩
    (.addSubImm .W64 .SUB .sp .sp 16 false) (by rfl) pc2 e.live ?_) ev2
  rw [op2_eq _ t2]
  refine congrStep (bodyStep (t := t3) e (loosen fm1) ⟨3,by decide⟩
    (.str .X64 (.gpr 1) (.Offset .sp 8)) (by rfl) pc3 e.live ?_) ev3
  rw [op3_eq _ t3 align w3]
  refine congrStep (bodyStep (t := t4) e (loosen fm4) ⟨4,by decide⟩
    (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 16)) (by rfl) pc4 e.live ?_) ev4
  rw [op4_eq _ t4 rd4]
  refine congrStep (bodyStep (t := t5) e (loosen fm4) ⟨5,by decide⟩
    (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 0) 8)) (by rfl) pc5 e.live ?_) ev5
  rw [op5_eq _ t5 rd5]
  refine congrStep (bodyStep (t := t6) e (loosen fm4) ⟨6,by decide⟩
    (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0)) (by rfl) pc6 e.live ?_) ev6
  rw [op6_eq _ t6 rd6]
  refine congrStep (bodyStep (t := t7) e (loosen fm4) ⟨7,by decide⟩
    (.str .X64 (.gpr 2) (.Offset .sp 0)) (by rfl) pc7 e.live ?_) ev7
  rw [op7_eq _ t7 align w7]
  refine congrStep (bodyStep (t := t8) e (loosen fm) ⟨8,by decide⟩
    (.bl 34348) (by rfl) pc8 e.live ?_) ev8
  rw [op8_eq _ t8]
  refine congrStep (bridgeStep (t := t9) e (loosen fm) ⟨0,by decide⟩
    (.adr true (.gpr 16) 49152) (by rfl) (by simpa [plus] using pc9) e.live ?_) ev9
  rw [op9_eq _ t9]
  refine congrStep (bridgeStep (t := t10) e (loosen fm) ⟨1,by decide⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 168)) (by rfl) pc10 e.live ?_) ev10
  rw [op10_eq _ t10 slotRead]
  refine congrStep (bridgeStep (t := t11) e (loosen fm) ⟨2,by decide⟩
    (.br (.gpr 16)) (by rfl) pc11 e.live ?_) ev11
  rw [op11_eq _ t11]
  exact .stop _ (.inl api)

end Quic.ShellFcntl.ARM64
