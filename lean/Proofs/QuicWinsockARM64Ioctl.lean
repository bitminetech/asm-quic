import Proofs.QuicWinsockARM64Request

namespace Quic.Winsock.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {k : Service} {p : Key} {s t u : State} {es : List Event}

set_option linter.unusedSimpArgs false in
theorem resetHead (e : Loaded .reset l p s) :
    Segment (engine .reset p) p s (leadPlan p .arm .reset) (resetEntry s) ∧
      (resetEntry s).pc = p.api := by
  let f := p.frame .arm .reset
  have g := e.geometry
  let t1 := reset0 s
  let t2 := reset1 t1
  let t3 := reset2 t2
  let t4 := reset3 t3
  let t5 := reset4 t4
  let t6 := reset5 t5
  let t7 := reset6 t6
  let t8 := reset7 t7
  let t9 := reset8 t8
  let t10 := reset9 t9
  let t11 := reset10 t10
  let t12 := reset11 t11
  let t13 := reset12 t12
  let t14 := reset13 t13
  let t15 := reset14 t14
  let t16 := reset15 t15
  let t17 := reset16 t16
  let t18 := reset17 t17
  let t19 := reset18 t18
  have dest : plus p.entry 60 + 0x1090 = p.stub := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001cbf0#64+l.slide)+60 + 0x1090 = 0x14001dcbc#64+l.slide
    bv_omega
  have fm := resetMemory e
  have fm1 : Frame .reset p s.mem t1.mem := pushed e
  obtain ⟨lo,hi⟩ := spillRooms g
  have ga := Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [e.sp];exact g.align)
  have w1 := e.stackWrite _ _ lo
  have w2 := e.stackWrite _ _ hi
  rw [← e.sp] at w1 w2
  have fd : t3.regs.read 0#5 = p.input := (e.inputs rfl).1
  have rd : t3.mem.canRead (reg t3 0) 8 = true := by
    change t3.mem.canRead (t3.regs.read 0#5) 8 = true
    rw [fd];exact fm1.readable _ _ (e.inputs rfl).2.2.1
  have frameSp4 : t4.sp = f := resetSp e
  have frameSp5 : t5.sp = f := resetSp e
  have frameSp6 : t6.sp = f := resetSp e
  have align := Quic.StreamAdvance.ARM64.spAligned_of_mod t4
    (by rw [frameSp4];exact alignedFrame g)
  have room : inside (p.stack .arm .reset) f 8 := by
    simpa [plus] using g.room 0 8 (by decide) (by decide)
  have fm5 : Frame .reset p s.mem t5.mem := by
    change Frame .reset p s.mem (t4.mem.write64 (t4.sp+8) (reg t4 1))
    rw [frameSp4]
    exact fm1.trans (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid (g.room 8 8 (by decide) (by decide)) h))
  have fm6 : Frame .reset p s.mem t6.mem := by
    change Frame .reset p s.mem (t5.mem.write64 t5.sp 0)
    rw [frameSp5]
    exact fm5.trans (MemoryFrame.word _ _ _ fun _ h => .inl (offset_in g.stackValid room h))
  have w4 : t4.mem.canWrite (t4.sp+8) 8 = true := by
    rw [frameSp4,MemoryFrame.writeable (show Frame .reset p s.mem t4.mem from fm1)]
    exact e.stackWrite _ _ (g.room 8 8 (by decide) (by decide))
  have w5 : t5.mem.canWrite t5.sp 8 = true := by
    rw [frameSp5,MemoryFrame.writeable fm5];exact e.stackWrite _ _ room
  have w6 : t6.mem.canWrite (t6.sp+16) 4 = true := by
    rw [frameSp6,MemoryFrame.writeable fm6];exact e.stackWrite _ _ (g.room 16 4 (by decide) (by decide))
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
  have ev2 : observe t2 (.addSubImm .W64 .SUB .sp .sp 32 false) = ⟨plus p.entry 8,4,[]⟩ := by
    simp only [observe,pc2]
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0)) = ⟨plus p.entry 12,4,[(.read,p.input,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc3,BitVec.sub_eq_add_neg,fd]
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.str .X64 (.gpr 1) (.Offset .sp 8)) = ⟨plus p.entry 16,4,[(.write,f+8,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc4,BitVec.sub_eq_add_neg,frameSp4]
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.str .X64 .xzr (.Offset .sp 0)) = ⟨plus p.entry 20,4,[(.write,f,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc5,BitVec.sub_eq_add_neg,frameSp5]
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.str .W32 .xzr (.Offset .sp 16)) = ⟨plus p.entry 24,4,[(.write,f+16,4)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc6,BitVec.sub_eq_add_neg,frameSp6]
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.moveWide .W32 .MOVZ (.gpr 1) 12 0) = ⟨plus p.entry 28,4,[]⟩ := by
    simp only [observe,pc7]
  have pc8 : t8.pc = plus p.entry 32 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.moveWide .W32 .MOVK (.gpr 1) 0x9800 16) = ⟨plus p.entry 32,4,[]⟩ := by
    simp only [observe,pc8]
  have pc9 : t9.pc = plus p.entry 36 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have ev9 : observe t9 (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) = ⟨plus p.entry 36,4,[]⟩ := by
    simp only [observe,pc9]
  have pc10 : t10.pc = plus p.entry 40 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have ev10 : observe t10 (.moveWide .W32 .MOVZ (.gpr 3) 4 0) = ⟨plus p.entry 40,4,[]⟩ := by
    simp only [observe,pc10]
  have pc11 : t11.pc = plus p.entry 44 := by
    change t10.pc+4 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have ev11 : observe t11 (.moveWide .W64 .MOVZ (.gpr 4) 0 0) = ⟨plus p.entry 44,4,[]⟩ := by
    simp only [observe,pc11]
  have pc12 : t12.pc = plus p.entry 48 := by
    change t11.pc+4 = _
    rw [pc11];simp [plus, BitVec.add_assoc]
  have ev12 : observe t12 (.moveWide .W32 .MOVZ (.gpr 5) 0 0) = ⟨plus p.entry 48,4,[]⟩ := by
    simp only [observe,pc12]
  have pc13 : t13.pc = plus p.entry 52 := by
    change t12.pc+4 = _
    rw [pc12];simp [plus, BitVec.add_assoc]
  have ev13 : observe t13 (.addSubImm .W64 .ADD (.gpr 6) .sp 20 false) = ⟨plus p.entry 52,4,[]⟩ := by
    simp only [observe,pc13]
  have pc14 : t14.pc = plus p.entry 56 := by
    change t13.pc+4 = _
    rw [pc13];simp [plus, BitVec.add_assoc]
  have ev14 : observe t14 (.moveWide .W64 .MOVZ (.gpr 7) 0 0) = ⟨plus p.entry 56,4,[]⟩ := by
    simp only [observe,pc14]
  have pc15 : t15.pc = plus p.entry 60 := by
    change t14.pc+4 = _
    rw [pc14];simp [plus, BitVec.add_assoc]
  have ev15 : observe t15 (.bl 0x1090) = ⟨plus p.entry 60,4,[]⟩ := by
    simp only [observe,pc15]
  have pc16 : t16.pc = p.stub := by
    change t15.pc + 0x1090 = _
    rw [pc15];exact dest
  have ev16 : observe t16 (.adr true (.gpr 16) 4096) = ⟨plus p.stub 0,4,[]⟩ := by
    simp only [observe,pc16];simp [plus]
  have pc17 : t17.pc = plus p.stub 4 := by
    change t16.pc+4 = _
    rw [pc16];simp [plus, BitVec.add_assoc]
  have slot : reg t17 16 + 0xbf8 = p.slot := by
    change (t16.pc &&& 0xfffffffffffff000#64)+4096+0xbf8 = _
    rw [pc16];exact thunkAddress e
  have slotRead : t17.mem.canRead (reg t17 16 + 0xbf8) 8 = true := by
    rw [slot];exact fm.readable _ _ e.slot
  have ev17 : observe t17 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 0xbf8)) = ⟨plus p.stub 4,4,[(.read,p.slot,8)]⟩ := by
    change (⟨t17.pc,4,[(.read,reg t17 16+0xbf8,8)]⟩ : Event) = _
    rw [pc17,slot]
  have pc18 : t18.pc = plus p.stub 8 := by
    change t17.pc+4 = _
    rw [pc17];simp [plus, BitVec.add_assoc]
  have ev18 : observe t18 (.br (.gpr 16)) = ⟨plus p.stub 8,4,[]⟩ := by
    simp only [observe,pc18]
  have api : t19.pc = p.api := by
    change t17.mem.read64 (reg t17 16 + 0xbf8) = _
    rw [slot];exact e.slotValue (t := t17) fm
  refine ⟨?_,api⟩
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.refl _ _) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) (by rfl) pc0 e.live ?_) ev0
  rw [reset0_eq _ s ga w1 w2]
  refine congrStep (bodyStep (t := t1) e fm1 ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live ?_) ev1
  rw [reset1_eq _ t1]
  refine congrStep (bodyStep (t := t2) e fm1 ⟨2,by decide⟩
    (.addSubImm .W64 .SUB .sp .sp 32 false) (by rfl) pc2 e.live ?_) ev2
  rw [reset2_eq _ t2]
  refine congrStep (bodyStep (t := t3) e fm1 ⟨3,by decide⟩
    (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 0) 0)) (by rfl) pc3 e.live ?_) ev3
  rw [reset3_eq _ t3 rd]
  refine congrStep (bodyStep (t := t4) e fm1 ⟨4,by decide⟩
    (.str .X64 (.gpr 1) (.Offset .sp 8)) (by rfl) pc4 e.live ?_) ev4
  rw [reset4_eq _ t4 align w4]
  refine congrStep (bodyStep (t := t5) e fm5 ⟨5,by decide⟩
    (.str .X64 .xzr (.Offset .sp 0)) (by rfl) pc5 e.live ?_) ev5
  rw [reset5_eq _ t5 align w5]
  refine congrStep (bodyStep (t := t6) e fm6 ⟨6,by decide⟩
    (.str .W32 .xzr (.Offset .sp 16)) (by rfl) pc6 e.live ?_) ev6
  rw [reset6_eq _ t6 align w6]
  refine congrStep (bodyStep (t := t7) e fm ⟨7,by decide⟩
    (.moveWide .W32 .MOVZ (.gpr 1) 12 0) (by rfl) pc7 e.live ?_) ev7
  rw [reset7_eq _ t7]
  refine congrStep (bodyStep (t := t8) e fm ⟨8,by decide⟩
    (.moveWide .W32 .MOVK (.gpr 1) 0x9800 16) (by rfl) pc8 e.live ?_) ev8
  rw [reset8_eq _ t8]
  refine congrStep (bodyStep (t := t9) e fm ⟨9,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false) (by rfl) pc9 e.live ?_) ev9
  rw [reset9_eq _ t9]
  refine congrStep (bodyStep (t := t10) e fm ⟨10,by decide⟩
    (.moveWide .W32 .MOVZ (.gpr 3) 4 0) (by rfl) pc10 e.live ?_) ev10
  rw [reset10_eq _ t10]
  refine congrStep (bodyStep (t := t11) e fm ⟨11,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 4) 0 0) (by rfl) pc11 e.live ?_) ev11
  rw [reset11_eq _ t11]
  refine congrStep (bodyStep (t := t12) e fm ⟨12,by decide⟩
    (.moveWide .W32 .MOVZ (.gpr 5) 0 0) (by rfl) pc12 e.live ?_) ev12
  rw [reset12_eq _ t12]
  refine congrStep (bodyStep (t := t13) e fm ⟨13,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 6) .sp 20 false) (by rfl) pc13 e.live ?_) ev13
  rw [reset13_eq _ t13]
  refine congrStep (bodyStep (t := t14) e fm ⟨14,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 7) 0 0) (by rfl) pc14 e.live ?_) ev14
  rw [reset14_eq _ t14]
  refine congrStep (bodyStep (t := t15) e fm ⟨15,by decide⟩
    (.bl 0x1090) (by rfl) pc15 e.live ?_) ev15
  rw [reset15_eq _ t15]
  refine congrStep (bridgeStep (t := t16) e fm ⟨0,by decide⟩
    (.adr true (.gpr 16) 4096) (by rfl) (by simpa [plus] using pc16) e.live ?_) ev16
  rw [reset16_eq _ t16]
  refine congrStep (bridgeStep (t := t17) e fm ⟨1,by decide⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 0xbf8)) (by rfl) pc17 e.live ?_) ev17
  rw [reset17_eq _ t17 slotRead]
  refine congrStep (bridgeStep (t := t18) e fm ⟨2,by decide⟩
    (.br (.gpr 16)) (by rfl) pc18 e.live ?_) ev18
  rw [reset18_eq _ t18]
  exact .stop _ (.inl api)

end Quic.Winsock.ARM64
