import Proofs.QuicShellFcntlARM64Head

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

theorem reloadGrants (e : Loaded l p s) (fr : Frame p s.mem t.mem) (sp : t.sp = p.sp-16) :
    t.spAligned = true ∧ t.mem.canRead t.sp 8 = true ∧ t.mem.canRead (t.sp+8) 8 = true := by
  obtain ⟨lo,hi⟩ := spillRooms e.geometry
  refine ⟨Quic.StreamAdvance.ARM64.spAligned_of_mod _ ?_,?_⟩
  · have align : p.sp.toNat % 16 = 0 := e.geometry.align
    have low := e.geometry.low
    have bound : 16 ≤ frameSize .arm := by decide
    rw [sp,show (p.sp-16).toNat = p.sp.toNat-16 from Quic.Winsock.sub_fit p.sp (d := 16) (by omega)]
    omega
  · rw [sp];exact ⟨fr.readable _ _ (e.stackRead _ _ lo),fr.readable _ _ (e.stackRead _ _ hi)⟩

theorem keep {v : State} {c : BitVec 32}
    (reply : Reply p (entryState s) c v)
    (fp : (op16 (op15 (op14 (op13 (op12 v))))).mem.read64 (v.sp+16) = reg s 29) :
    Preserved s (op18 (op17 (op16 (op15 (op14 (op13 (op12 v))))))) := by
  refine ⟨?_,reply.keep.2.1,reply.keep.2.2⟩
  intro j lo hi
  have ne (n : BitVec 5) (h : n.toNat < 18 ∨ 30 ≤ n.toNat) : j ≠ n := by
    intro eq;subst j;omega
  have n0 := ne 0#5 (by decide)
  have n1 := ne 1#5 (by decide)
  have n2 := ne 2#5 (by decide)
  have n9 := ne 9#5 (by decide)
  have n16 := ne 16#5 (by decide)
  have n30 := ne 30#5 (by decide)

  have h := reply.keep.1 j lo hi
  by_cases n29 : j = 29#5
  · subst j
    exact fp
  · simp only [entryState,op0,op1,op2,op3,op4,op5,op6,op7,op8,op9,op10,op11,
      op12,op13,op14,op15,op16,op17,op18,reg,RegFile.read,RegFile.write] at h ⊢
    simp [n0,n1,n2,n9,n16,n30,n29] at h ⊢
    exact h

theorem outputRestores (g : Geometry .arm p) {m n : Memory}
    (scope : MemoryFrame p.outSlot.Contains m n)
    (fp : m.read64 (p.sp-16) = reg s 29) (lr : m.read64 (p.sp-16+8) = p.ret) :
    n.read64 (p.sp-16) = reg s 29 ∧ n.read64 (p.sp-16+8) = p.ret := by
  obtain ⟨lo,hi⟩ := spillRooms g
  have sep := g.arguments.2.2.2.2.1
  exact ⟨(MemoryFrame.read64 scope _ fun _ h inOut =>
      sep _ inOut (offset_in g.stackValid lo h)).trans fp,
    (MemoryFrame.read64 scope _ fun _ h inOut =>
      sep _ inOut (offset_in g.stackValid hi h)).trans lr⟩

theorem saved (e : Loaded l p s) {v : State} {c : BitVec 32}
    (reply : Reply p (entryState s) c v) :
    v.mem.read64 (p.frame .arm+8) = p.output ∧
    v.mem.read64 (p.sp-16) = reg s 29 ∧ v.mem.read64 (p.sp-16+8) = p.ret := by
  let f := p.frame .arm
  have g := e.geometry
  have lo := g.low
  change 32 + _ + _ ≤ p.sp.toNat at lo
  have fn : f.toNat = p.sp.toNat - 32 := g.frame_nat
  have fp : (p.sp-16).toNat = p.sp.toNat-16 :=
    Quic.Winsock.sub_fit p.sp (d := 16) (by omega)
  have lr : (p.sp-16+8).toNat = p.sp.toNat-8 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · change (p.sp-16).toNat+8 = _;omega
    · change (p.sp-16).toNat+8 < 2^64;omega
  have fa : (f+8).toNat = f.toNat+8 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change f.toNat+8 < 2^64;omega
  obtain ⟨l1,l2⟩ := spillRooms g
  have loc : s.sp-16-16 = f := by rw [e.sp];change p.sp-16-16 = p.sp-32;bv_omega
  let u := op6 (op5 (op4 (op3 (op2 (op1 (op0 s))))))
  have stack : (entryState s).mem =
      (((s.mem.write64 (p.sp-16) (reg s 29)).write64 (p.sp-16+8) p.ret).write64
        (f+8) p.output).write64 f (reg u 2) := by
    change ((op0 s).mem.write64 (s.sp-16-16+8) (reg s 1)).write64 (s.sp-16-16) (reg u 2) = _
    rw [loc,e.inputs.2.1]
    simp only [op0,e.sp,e.ret]
  rw [hold g reply (f+8) (g.room 8 8 (by decide) (by decide)) (Nat.le_of_eq fa.symm),
      hold g reply _ l1 (by change f.toNat+8 ≤ _;omega),
      hold g reply _ l2 (by change f.toNat+8 ≤ _;omega),stack]
  have d : f = p.sp-32 := rfl
  rw [d]
  refine ⟨?_,?_,?_⟩
  · rw [Quic.StreamCredit.ARM64.read64_write64_other,
        Quic.StreamCredit.ARM64.read64_write64]
    intro i hi j hj;bv_omega
  · rw [Quic.StreamCredit.ARM64.read64_write64_other,
        Quic.StreamCredit.ARM64.read64_write64_other,
        Quic.StreamCredit.ARM64.read64_write64_other,
        Quic.StreamCredit.ARM64.read64_write64]
    all_goals intro i hi j hj;bv_omega
  · rw [Quic.StreamCredit.ARM64.read64_write64_other,
        Quic.StreamCredit.ARM64.read64_write64_other,
        Quic.StreamCredit.ARM64.read64_write64]
    all_goals intro i hi j hj;bv_omega

theorem finishFullFrame (e : Loaded l p s) {v : State} {c : BitVec 32}
    (reply : Reply p (entryState s) c v) :
    ∃ t, Segment (engine p) p v (tailPlan p .arm) t ∧ model.Post p s c t ∧
      (∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true) ∧
      (∀ x, p.slotRegion.Contains x → t.mem.read8 x = v.mem.read8 x) := by
  let f := p.frame .arm
  obtain ⟨_,_,ready,_,before⟩ := reach e
  have fm := MemoryFrame.trans (loosen before) (replyFrame reply)
  let t1 := op12 v
  let t2 := op13 t1
  let t3 := op14 t2
  let t4 := op15 t3
  let t5 := op16 t4
  let t6 := op17 t5
  let t7 := op18 t6
  have start : v.pc = plus p.entry 36 := reply.pc.trans ready.2.2.2.1
  have frameSp0 : v.sp = f := reply.sp.trans ready.2.1
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod v (by rw [frameSp0];exact alignedFrame e.geometry)
  have rd : v.mem.canRead (v.sp+8) 8 = true := by
    rw [frameSp0]
    exact fm.readable _ _ (e.stackRead _ _ (e.geometry.room 8 8 (by decide) (by decide)))
  have outPtr : t2.regs.read 9#5 = p.output := by
    change v.mem.read64 (v.sp+8) = _
    rw [frameSp0];exact (saved e reply).1
  have outEq : reg t2 9 = p.output := outPtr
  have data : reg t2 0 = c.zeroExtend 64 := by
    change ((reg v 0).setWidth 32).setWidth 64 = _
    rw [reply.result]
  have writable : t2.mem.canWrite (reg t2 9) 8 = true := by
    rw [outEq,MemoryFrame.writeable (show Frame p s.mem t2.mem from fm)]
    exact e.inputs.2.2.2
  have store : t5.mem = v.mem.write64 p.output (c.zeroExtend 64) := by
    change v.mem.write64 (reg t2 9) (reg t2 0) = _
    rw [outEq,data]
  have outFr : MemoryFrame p.outSlot.Contains v.mem t5.mem := by
    rw [store]
    exact MemoryFrame.word _ _ _ fun _ h => offset_in e.geometry.arguments.2.1
      (show inside p.outSlot p.output 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) h
  have after := fm.trans (outFr.weaken (fun _ h => .inr (.inl h)))
  have top : v.sp+16 = p.sp-16 := by
    rw [frameSp0];change p.sp-32+16 = p.sp-16;bv_omega
  have restoreSp : t5.sp = p.sp-16 := top
  obtain ⟨aligned,g1,g2⟩ := reloadGrants (t := t5) e after restoreSp
  obtain ⟨_,a,b⟩ := saved e reply
  obtain ⟨keepfp,keeplr⟩ := outputRestores (s := s) e.geometry outFr a b
  rw [← top] at keepfp keeplr
  have slotFixed (x) (hit : p.slotRegion.Contains x) : t7.mem.read8 x = v.mem.read8 x :=
    outFr.outside x (e.geometry.protectedSlot x hit).2
  have donePC : t7.pc = p.ret := keeplr
  refine ⟨t7,?_,⟨donePC,⟨reply.live,donePC.trans e.ret.symm,?_,funext after.perm,
    keep reply keepfp⟩,rfl,?_,after.outside⟩,after.readable,slotFixed⟩
  rotate_left
  · change v.sp+16+16 = s.sp
    rw [top,e.sp];bv_omega
  · change t5.mem.read64 p.output = c.zeroExtend 64
    rw [store,Quic.StreamCredit.ARM64.read64_write64]
  have pc0 : v.pc = plus p.entry 36 := by
    exact start
  have ev0 : observe v (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8)) = ⟨plus p.entry 36,4,[(.read,f+8,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc0,BitVec.sub_eq_add_neg,frameSp0]
  have pc1 : t1.pc = plus p.entry 40 := by
    change v.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 40,4,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.pc = plus p.entry 44 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .X64 (.gpr 0) (.Offset (.gpr 9) 0)) = ⟨plus p.entry 44,4,[(.write,p.output,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc2,BitVec.sub_eq_add_neg,outPtr]
  have pc3 : t3.pc = plus p.entry 48 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 48,4,[]⟩ := by
    simp only [observe,pc3]
  have pc4 : t4.pc = plus p.entry 52 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD .sp .sp 16 false) = ⟨plus p.entry 52,4,[]⟩ := by
    simp only [observe,pc4]
  have pc5 : t5.pc = plus p.entry 56 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) = ⟨plus p.entry 56,4,[(.read,p.sp - 16,16)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc5,BitVec.sub_eq_add_neg,restoreSp]
  have pc6 : t6.pc = plus p.entry 60 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.ret (.gpr 30)) = ⟨plus p.entry 60,4,[]⟩ := by
    simp only [observe,pc6]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm ⟨9,by decide⟩
    (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8)) (by rfl) pc0 reply.live ?_) ev0
  rw [op12_eq _ v al rd]
  refine congrStep (bodyStep (t := t1) e fm ⟨10,by decide⟩
    (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) (by rfl) pc1 reply.live ?_) ev1
  rw [op13_eq _ t1]
  refine congrStep (bodyStep (t := t2) e fm ⟨11,by decide⟩
    (.str .X64 (.gpr 0) (.Offset (.gpr 9) 0)) (by rfl) pc2 reply.live ?_) ev2
  rw [op14_eq _ t2 writable]
  refine congrStep (bodyStep (t := t3) e after ⟨12,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc3 reply.live ?_) ev3
  rw [op15_eq _ t3]
  refine congrStep (bodyStep (t := t4) e after ⟨13,by decide⟩
    (.addSubImm .W64 .ADD .sp .sp 16 false) (by rfl) pc4 reply.live ?_) ev4
  rw [op16_eq _ t4]
  refine congrStep (bodyStep (t := t5) e after ⟨14,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) (by rfl) pc5 reply.live ?_) ev5
  rw [op17_eq _ t5 aligned g1 g2]
  refine congrStep (bodyStep (t := t6) e after ⟨15,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc6 reply.live ?_) ev6
  rw [op18_eq _ t6]
  exact .stop _ (.inr donePC)

theorem finish (e : Loaded l p s) {v : State} {c : BitVec 32}
    (reply : Reply p (entryState s) c v) :
    ∃ t, Segment (engine p) p v (tailPlan p .arm) t ∧ model.Post p s c t := by
  obtain ⟨t,path,out,_⟩ := finishFullFrame e reply
  exact ⟨t,path,out⟩

theorem verified : model.Verified := by
  intro l p s load
  have e : Loaded l p s := load
  obtain ⟨head,api,native,actual,_⟩ := reach e
  refine ⟨⟨e.geometry,e.geometry.safe,?_⟩,entryState s,head,api,native,actual,
    fun c _ => possible _ c,fun _ _ _ reply => finish e reply⟩
  change 12+1+7 ≤ 27
  decide

theorem macos_equal : Expected := verified.equal

end Quic.ShellFcntl.ARM64
