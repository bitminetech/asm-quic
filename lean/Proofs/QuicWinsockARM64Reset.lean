import Proofs.QuicWinsockARM64Ioctl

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

theorem resetKeep {v : State} {c : BitVec 32}
    (reply : Reply .reset p (resetEntry s) c v)
    (fp : (reset23 (reset22 (reset21 (reset20 (reset19 v))))).mem.read64 (v.sp+32) = reg s 29) :
    Preserved s (reset25 (reset24 (reset23 (reset22 (reset21 (reset20 (reset19 v))))))) := by
  refine ⟨?_,reply.keep.2.1,reply.keep.2.2⟩
  intro j lo hi
  have ne (n : BitVec 5) (h : n.toNat < 18 ∨ 30 ≤ n.toNat) : j ≠ n := by
    intro eq;subst j;omega
  have n0 := ne 0#5 (by decide)
  have n1 := ne 1#5 (by decide)
  have n2 := ne 2#5 (by decide)
  have n3 := ne 3#5 (by decide)
  have n4 := ne 4#5 (by decide)
  have n5 := ne 5#5 (by decide)
  have n6 := ne 6#5 (by decide)
  have n7 := ne 7#5 (by decide)
  have n9 := ne 9#5 (by decide)
  have n16 := ne 16#5 (by decide)
  have n30 := ne 30#5 (by decide)

  have h := reply.keep.1 j lo hi
  by_cases n29 : j = 29#5
  · subst j
    exact fp
  · simp only [resetEntry,reset0,reset1,reset2,reset3,reset4,reset5,reset6,reset7,reset8,
      reset9,reset10,reset11,reset12,reset13,reset14,reset15,reset16,reset17,reset18,
      reset19,reset20,reset21,reset22,reset23,reset24,reset25,reg,RegFile.read,RegFile.write] at h ⊢
    simp [n0,n1,n2,n3,n4,n5,n6,n7,n9,n16,n30,n29] at h ⊢
    exact h

theorem outputRestores (g : Geometry .arm .reset p) {m n : Memory}
    (scope : MemoryFrame p.outSlot.Contains m n)
    (fp : m.read64 (p.sp-16) = reg s 29) (lr : m.read64 (p.sp-16+8) = p.ret) :
    n.read64 (p.sp-16) = reg s 29 ∧ n.read64 (p.sp-16+8) = p.ret := by
  obtain ⟨lo,hi⟩ := spillRooms g
  have sep := (g.arguments rfl).2.2.2.2.1
  exact ⟨(MemoryFrame.read64 scope _ fun _ h inOut =>
      sep _ inOut (offset_in g.stackValid lo h)).trans fp,
    (MemoryFrame.read64 scope _ fun _ h inOut =>
      sep _ inOut (offset_in g.stackValid hi h)).trans lr⟩

set_option linter.unusedSimpArgs false in
theorem resetFinishFullFrame (e : Loaded .reset l p s) {c : BitVec 32} {v : State}
    (reply : Reply .reset p (resetEntry s) c v) :
    ∃ t, Segment (engine .reset p) p v (tailPlan p .arm .reset) t ∧
      (model .reset).Post p s c t ∧
      (∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true) := by
  let f := p.frame .arm .reset
  have ready := resetReady e
  have fm := MemoryFrame.trans (resetMemory e) (replyFrame reply)
  let t1 := reset19 v
  let t2 := reset20 t1
  let t3 := reset21 t2
  let t4 := reset22 t3
  let t5 := reset23 t4
  let t6 := reset24 t5
  let t7 := reset25 t6

  have start : v.pc = plus p.entry 64 := reply.pc.trans ready.2.2.2.1
  have nativeSp : v.sp = f := reply.sp.trans ready.2.1
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod v (by rw [nativeSp];exact alignedFrame e.geometry)
  have rd : v.mem.canRead (v.sp+8) 8 = true := by
    rw [nativeSp]
    exact fm.readable _ _ (e.stackRead _ _ (e.geometry.room 8 8 (by decide) (by decide)))
  have outPtr : t2.regs.read 9#5 = p.output := resetOutPtr e reply
  have outEq : reg t2 9 = p.output := outPtr
  have data : reg t2 0 = c.zeroExtend 64 := by
    change ((reg v 0).setWidth 32).setWidth 64 = _
    rw [reply.result]
  have writable : t2.mem.canWrite (reg t2 9) 8 = true := by
    rw [outEq,MemoryFrame.writeable (show Frame .reset p s.mem t2.mem from fm)]
    exact (e.inputs rfl).2.2.2
  have store : t5.mem = v.mem.write64 p.output (c.zeroExtend 64) := by
    change v.mem.write64 (reg t2 9) (reg t2 0) = _
    rw [outEq,data]
  have outFr : MemoryFrame p.outSlot.Contains v.mem t5.mem := by
    rw [store]
    exact MemoryFrame.word _ _ _ fun _ h => offset_in (e.geometry.arguments rfl).2.1
      (show inside p.outSlot p.output 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) h
  have after := fm.trans (outFr.weaken (fun _ h => .inr ⟨rfl,h⟩))
  have top : v.sp+32 = p.sp-16 := by
    rw [nativeSp];change p.sp-48+32 = p.sp-16;bv_omega
  have restoreSp : t5.sp = p.sp-16 := top
  obtain ⟨aligned,g1,g2⟩ := reloadGrants (t := t5) e after restoreSp
  obtain ⟨fp,lr⟩ := resetSpilled e
  obtain ⟨a,b⟩ := savedPair e.geometry (replyArea reply) fp lr
  obtain ⟨keepfp,keeplr⟩ := outputRestores e.geometry outFr a b
  rw [← top] at keepfp keeplr
  have donePC : t7.pc = p.ret := keeplr
  refine ⟨t7,?_,⟨donePC,⟨reply.live,donePC.trans e.ret.symm,?_,funext after.perm,
    resetKeep reply keepfp⟩,rfl,?_,after.outside⟩,after.readable⟩
  rotate_left
  · change v.sp+32+16 = s.sp
    rw [top,e.sp];bv_omega
  · change some (t5.mem.read64 p.output) = some (c.zeroExtend 64)
    rw [store,Quic.StreamCredit.ARM64.read64_write64]
  have pc0 : v.pc = plus p.entry 64 := by
    exact start
  have ev0 : observe v (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8)) = ⟨plus p.entry 64,4,[(.read,f+8,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc0,BitVec.sub_eq_add_neg,nativeSp]
  have pc1 : t1.pc = plus p.entry 68 := by
    change v.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 68,4,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .X64 (.gpr 0) (.Offset (.gpr 9) 0)) = ⟨plus p.entry 72,4,[(.write,p.output,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc2,BitVec.sub_eq_add_neg,outPtr]
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 76,4,[]⟩ := by
    simp only [observe,pc3]
  have pc4 : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD .sp .sp 32 false) = ⟨plus p.entry 80,4,[]⟩ := by
    simp only [observe,pc4]
  have pc5 : t5.pc = plus p.entry 84 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) = ⟨plus p.entry 84,4,[(.read,p.sp - 16,16)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc5,BitVec.sub_eq_add_neg,restoreSp]
  have pc6 : t6.pc = plus p.entry 88 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.ret (.gpr 30)) = ⟨plus p.entry 88,4,[]⟩ := by
    simp only [observe,pc6]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm ⟨16,by decide⟩
    (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 8)) (by rfl) pc0 reply.live ?_) ev0
  rw [reset19_eq _ v al rd]
  refine congrStep (bodyStep (t := t1) e fm ⟨17,by decide⟩
    (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) (by rfl) pc1 reply.live ?_) ev1
  rw [reset20_eq _ t1]
  refine congrStep (bodyStep (t := t2) e fm ⟨18,by decide⟩
    (.str .X64 (.gpr 0) (.Offset (.gpr 9) 0)) (by rfl) pc2 reply.live ?_) ev2
  rw [reset21_eq _ t2 writable]
  refine congrStep (bodyStep (t := t3) e after ⟨19,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc3 reply.live ?_) ev3
  rw [reset22_eq _ t3]
  refine congrStep (bodyStep (t := t4) e after ⟨20,by decide⟩
    (.addSubImm .W64 .ADD .sp .sp 32 false) (by rfl) pc4 reply.live ?_) ev4
  rw [reset23_eq _ t4]
  refine congrStep (bodyStep (t := t5) e after ⟨21,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) (by rfl) pc5 reply.live ?_) ev5
  rw [reset24_eq _ t5 aligned g1 g2]
  refine congrStep (bodyStep (t := t6) e after ⟨22,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc6 reply.live ?_) ev6
  rw [reset25_eq _ t6]
  exact .stop _ (.inr donePC)

theorem resetFinish (e : Loaded .reset l p s) {c : BitVec 32} {v : State}
    (reply : Reply .reset p (resetEntry s) c v) :
    ∃ t, Segment (engine .reset p) p v (tailPlan p .arm .reset) t ∧
      (model .reset).Post p s c t := by
  obtain ⟨t,path,out,_⟩ := resetFinishFullFrame e reply
  exact ⟨t,path,out⟩

theorem reset_verified : (model .reset).Verified := by
  intro l p s load
  have e : Loaded .reset l p s := load
  obtain ⟨head,api⟩ := resetHead e
  refine ⟨⟨e.geometry,e.geometry.safe,plan_length p .arm .reset⟩,resetEntry s,
    head,api,resetReady e,(resetArgs e),fun code _ => possible _ code,?_⟩
  intro code _ v reply
  exact resetFinish e reply

theorem reset_equal : ResetExpected := reset_verified.equal

end Quic.Winsock.ARM64
