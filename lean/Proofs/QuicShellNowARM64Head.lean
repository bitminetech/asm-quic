import Proofs.QuicShellNowARM64Native

namespace Quic.ShellNow.ARM64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.Winsock.ARM64 (observe words Executable reg Preserved ABI)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {p : Key} {s t u : State} {es : List Event}

theorem spillRooms (g : Geometry .arm p) :
    inside (p.stack .arm) (p.sp-16) 8 ∧ inside (p.stack .arm) (p.sp-16+8) 8 := by
  obtain ⟨lo,hi⟩ := g.spill
  have max := g.stackValid
  have eq : (p.sp-16+8).toNat = (p.sp-16).toNat+8 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (p.sp-16).toNat + 8 < 2^64
      unfold Region.Valid at max
      omega
  unfold inside
  rw [eq]
  omega

theorem pushed (e : Loaded l p s) : Frame p s.mem (op0 s).mem := by
  obtain ⟨lo,hi⟩ := spillRooms e.geometry
  simp only [op0,e.sp]
  exact MemoryFrame.trans
    (MemoryFrame.word _ _ _ (fun _ lt => .inl (offset_in e.geometry.stackValid lo lt)))
    (MemoryFrame.word _ _ _ (fun _ lt => .inl (offset_in e.geometry.stackValid hi lt)))

set_option linter.unusedSimpArgs false

def counterEntry (s : State) : State :=
  op8 (op7 (op6 (op5 (op4 (op3 (op2 (op1 (op0 s))))))))

theorem counterPath (e : Loaded l p s) :
    Segment (engine p) p s (leadPlan p .arm) (counterEntry s) ∧
    (counterEntry s).pc = p.api .counter ∧
    Native .counter p (counterEntry s) ∧ Frame p s.mem (counterEntry s).mem := by
  let f := p.frame .arm
  have g := e.geometry
  let t1 := op0 s
  let t2 := op1 t1
  let t3 := op2 t2
  let t4 := op3 t3
  let t5 := op4 t4
  let t6 := op5 t5
  let t7 := op6 t6
  let t8 := op7 t7
  let t9 := op8 t8
  have dest : plus p.entry 20 + 3956 = p.stub .counter := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001ccf0#64+l.slide)+20 + 3956 = 0x14001dc78#64+l.slide
    bv_omega
  have fm1 : Frame p s.mem t1.mem := pushed e
  obtain ⟨lo,hi⟩ := spillRooms g
  have ga := Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [e.sp];exact g.align)
  have w1 := e.stackWrite _ _ lo
  have w2 := e.stackWrite _ _ hi
  rw [← e.sp] at w1 w2
  have frameSp3 : t3.sp = f := by
    change s.sp-16-32 = p.sp-48
    rw [e.sp];bv_omega
  have align := Quic.StreamAdvance.ARM64.spAligned_of_mod t3
    (by rw [frameSp3];exact alignedFrame g)
  have w3 : t3.mem.canWrite (t3.sp+16) 8 = true := by
    rw [frameSp3,MemoryFrame.writeable (show Frame p s.mem t3.mem from fm1)]
    exact e.stackWrite _ _ (g.room 16 8 (by decide) (by decide))
  have fm : Frame p s.mem t4.mem := by
    change Frame p s.mem (t3.mem.write64 (t3.sp+16) (reg t3 0))
    rw [frameSp3]
    exact fm1.trans (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid (g.room 16 8 (by decide) (by decide)) h))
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
  have ev3 : observe t3 (.str .X64 (.gpr 0) (.Offset .sp 16)) = ⟨plus p.entry 12,4,[(.write,f+16,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc3,BitVec.sub_eq_add_neg,frameSp3]
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) = ⟨plus p.entry 16,4,[]⟩ := by
    simp only [observe,pc4]
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.bl 3956) = ⟨plus p.entry 20,4,[]⟩ := by
    simp only [observe,pc5]
  have pc6 : t6.pc = p.stub .counter := by
    change t5.pc + 3956 = _
    rw [pc5];exact dest
  have ev6 : observe t6 (.adr true (.gpr 16) 4096) = ⟨plus (p.stub .counter) 0,4,[]⟩ := by
    simp only [observe,pc6];simp [plus]
  have pc7 : t7.pc = plus (p.stub .counter) 4 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have slot : reg t7 16 + 3000 = p.slot .counter := by
    change (t6.pc &&& 0xfffffffffffff000#64)+4096+3000 = _
    rw [pc6];exact thunkAddress .counter e
  have slotRead : t7.mem.canRead (reg t7 16 + 3000) 8 = true := by
    rw [slot];exact fm.readable _ _ (e.slot .counter)
  have api : t9.pc = p.api .counter := by
    change t7.mem.read64 (reg t7 16 + 3000) = _
    rw [slot];exact e.slotValue .counter (t := t7) fm
  have sp : t9.sp = f := frameSp3
  have buf : reg t9 0 = buffer .counter p := frameSp3
  have ret : reg t9 30 = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have room := bufferRoom .counter g
  refine ⟨?_,api,⟨e.live,sp,by erw [sp];exact alignedFrame g,ret,buf,?_,?_⟩,fm⟩
  case refine_2 => erw [buf];exact room
  case refine_3 =>
    erw [buf,MemoryFrame.writeable (show Frame p s.mem t9.mem from fm)]
    exact e.stackWrite _ _ room
  have ev7 : observe t7 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3000)) = ⟨plus (p.stub .counter) 4,4,[(.read,p.slot .counter,8)]⟩ := by
    change (⟨t7.pc,4,[(.read,reg t7 16+3000,8)]⟩ : Event) = _
    rw [pc7,slot]
  have pc8 : t8.pc = plus (p.stub .counter) 8 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.br (.gpr 16)) = ⟨plus (p.stub .counter) 8,4,[]⟩ := by
    simp only [observe,pc8]
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.refl _ _) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-16))) (by rfl) pc0 e.live ?_) ev0
  rw [op0_eq _ s ga w1 w2]
  refine congrStep (bodyStep (t := t1) e fm1 ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live ?_) ev1
  rw [op1_eq _ t1]
  refine congrStep (bodyStep (t := t2) e fm1 ⟨2,by decide⟩
    (.addSubImm .W64 .SUB .sp .sp 32 false) (by rfl) pc2 e.live ?_) ev2
  rw [op2_eq _ t2]
  refine congrStep (bodyStep (t := t3) e fm1 ⟨3,by decide⟩
    (.str .X64 (.gpr 0) (.Offset .sp 16)) (by rfl) pc3 e.live ?_) ev3
  rw [op3_eq _ t3 align w3]
  refine congrStep (bodyStep (t := t4) e fm ⟨4,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false) (by rfl) pc4 e.live ?_) ev4
  rw [op4_eq _ t4]
  refine congrStep (bodyStep (t := t5) e fm ⟨5,by decide⟩
    (.bl 3956) (by rfl) pc5 e.live ?_) ev5
  rw [op5_eq _ t5]
  refine congrStep (bridgeStep .counter (t := t6) e fm ⟨0,by decide⟩
    (.adr true (.gpr 16) 4096) (by rfl) (by simpa [plus] using pc6) e.live ?_) ev6
  rw [op6_eq _ t6]
  refine congrStep (bridgeStep .counter (t := t7) e fm ⟨1,by decide⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3000)) (by rfl) pc7 e.live ?_) ev7
  rw [op7_eq _ t7 slotRead]
  refine congrStep (bridgeStep .counter (t := t8) e fm ⟨2,by decide⟩
    (.br (.gpr 16)) (by rfl) pc8 e.live ?_) ev8
  rw [op8_eq _ t8]
  exact .stop _ (.inr ⟨.counter,api⟩)

def frequencyEntry (s : State) : State :=
  op13 (op12 (op11 (op10 (op9 s))))

theorem frequencyPath (e : Loaded l p s) {v : State} {ticks : Address}
    (reply : Reply .counter p (counterEntry s) ticks v)
    (ready : Native .counter p (counterEntry s)) (fr : Frame p s.mem v.mem) :
    Segment (engine p) p v (middlePlan p .arm) (frequencyEntry v) ∧
    (frequencyEntry v).pc = p.api .frequency ∧
    Native .frequency p (frequencyEntry v) ∧ Frame p s.mem (frequencyEntry v).mem := by
  let f := p.frame .arm
  have g := e.geometry
  let t1 := op9 v
  let t2 := op10 t1
  let t3 := op11 t2
  let t4 := op12 t3
  let t5 := op13 t4
  have dest : plus p.entry 28 + 3960 = p.stub .frequency := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001ccf0#64+l.slide)+28 + 3960 = 0x14001dc84#64+l.slide
    bv_omega
  have start : v.pc = plus p.entry 24 := reply.pc.trans ready.2.2.2.1
  have vsp : v.sp = f := reply.sp.trans ready.2.1
  have fm := fr
  have pc0 : v.pc = plus p.entry 24 := by
    exact start
  have ev0 : observe v (.addSubImm .W64 .ADD (.gpr 0) .sp 8 false) = ⟨plus p.entry 24,4,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.pc = plus p.entry 28 := by
    change v.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.bl 3960) = ⟨plus p.entry 28,4,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.pc = p.stub .frequency := by
    change t1.pc + 3960 = _
    rw [pc1];exact dest
  have ev2 : observe t2 (.adr true (.gpr 16) 4096) = ⟨plus (p.stub .frequency) 0,4,[]⟩ := by
    simp only [observe,pc2];simp [plus]
  have pc3 : t3.pc = plus (p.stub .frequency) 4 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have slot : reg t3 16 + 3008 = p.slot .frequency := by
    change (t2.pc &&& 0xfffffffffffff000#64)+4096+3008 = _
    rw [pc2];exact thunkAddress .frequency e
  have slotRead : t3.mem.canRead (reg t3 16 + 3008) 8 = true := by
    rw [slot];exact fm.readable _ _ (e.slot .frequency)
  have api : t5.pc = p.api .frequency := by
    change t3.mem.read64 (reg t3 16 + 3008) = _
    rw [slot];exact e.slotValue .frequency (t := t3) fm
  have sp : t5.sp = f := vsp
  have buf : reg t5 0 = buffer .frequency p := congrArg (· + 8) vsp
  have ret : reg t5 30 = plus p.entry 32 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have room := bufferRoom .frequency g
  refine ⟨?_,api,⟨reply.live,sp,by erw [sp];exact alignedFrame g,ret,buf,?_,?_⟩,fm⟩
  case refine_2 => erw [buf];exact room
  case refine_3 =>
    erw [buf,MemoryFrame.writeable (show Frame p s.mem t5.mem from fm)]
    exact e.stackWrite _ _ room
  have ev3 : observe t3 (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3008)) = ⟨plus (p.stub .frequency) 4,4,[(.read,p.slot .frequency,8)]⟩ := by
    change (⟨t3.pc,4,[(.read,reg t3 16+3008,8)]⟩ : Event) = _
    rw [pc3,slot]
  have pc4 : t4.pc = plus (p.stub .frequency) 8 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.br (.gpr 16)) = ⟨plus (p.stub .frequency) 8,4,[]⟩ := by
    simp only [observe,pc4]
  simp only [middlePlan]
  refine congrStep (bodyStep (t := v) e fm ⟨6,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 0) .sp 8 false) (by rfl) pc0 reply.live ?_) ev0
  rw [op9_eq _ v]
  refine congrStep (bodyStep (t := t1) e fm ⟨7,by decide⟩
    (.bl 3960) (by rfl) pc1 reply.live ?_) ev1
  rw [op10_eq _ t1]
  refine congrStep (bridgeStep .frequency (t := t2) e fm ⟨0,by decide⟩
    (.adr true (.gpr 16) 4096) (by rfl) (by simpa [plus] using pc2) reply.live ?_) ev2
  rw [op11_eq _ t2]
  refine congrStep (bridgeStep .frequency (t := t3) e fm ⟨1,by decide⟩
    (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 3008)) (by rfl) pc3 reply.live ?_) ev3
  rw [op12_eq _ t3 slotRead]
  refine congrStep (bridgeStep .frequency (t := t4) e fm ⟨2,by decide⟩
    (.br (.gpr 16)) (by rfl) pc4 reply.live ?_) ev4
  rw [op13_eq _ t4]
  exact .stop _ (.inr ⟨.frequency,api⟩)


end Quic.ShellNow.ARM64
