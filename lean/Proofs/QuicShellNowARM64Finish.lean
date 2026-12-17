import Proofs.QuicShellNowARM64Value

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


theorem outputRestores (g : Geometry .arm p) {m n : Memory}
    (scope : MemoryFrame p.outSlot.Contains m n)
    (fp : m.read64 (p.sp-16) = reg s 29) (lr : m.read64 (p.sp-16+8) = p.ret) :
    n.read64 (p.sp-16) = reg s 29 ∧ n.read64 (p.sp-16+8) = p.ret := by
  obtain ⟨lo,hi⟩ := spillRooms g
  have sep := g.disjoint
  exact ⟨(MemoryFrame.read64 scope _ fun _ h inOut =>
      sep _ inOut (offset_in g.stackValid lo h)).trans fp,
    (MemoryFrame.read64 scope _ fun _ h inOut =>
      sep _ inOut (offset_in g.stackValid hi h)).trans lr⟩

set_option linter.unusedSimpArgs false in
def doneState (s : State) : State :=
  op29 (op28 (op27 (op26 (op25 (op24 (op23 (op22 (op21 (op20 (op19 (op18 (op17 (op16 (op15 (op14 s)))))))))))))))

theorem keep {x v : State} {ticks freq : Address}
    (first : Reply .counter p (counterEntry s) ticks x)
    (second : Reply .frequency p (frequencyEntry x) freq v)
    (fp : reg (doneState v) 29 = reg s 29) : Preserved s (doneState v) := by
  refine ⟨?_,fun j lo hi => (second.keep.2.1 j lo hi).trans (first.keep.2.1 j lo hi),
    second.keep.2.2.trans first.keep.2.2⟩
  intro j lo hi
  have ne (n : BitVec 5) (h : n.toNat < 18 ∨ 30 ≤ n.toNat) : j ≠ n := by
    intro eq;subst j;omega
  by_cases n29 : j = 29#5
  · subst j;exact fp
  have n0 := ne 0#5 (by decide)
  have n9 := ne 9#5 (by decide)
  have n10 := ne 10#5 (by decide)
  have n11 := ne 11#5 (by decide)
  have n12 := ne 12#5 (by decide)
  have n13 := ne 13#5 (by decide)
  have n16 := ne 16#5 (by decide)
  have n30 := ne 30#5 (by decide)
  have h := first.keep.1 j lo hi
  have h' := second.keep.1 j lo hi
  have pass : reg (counterEntry s) j = reg s j := by
    simp [counterEntry,op0,op1,op2,op3,op4,op5,op6,op7,op8,reg,RegFile.read,RegFile.write,
      n29,n0,n16,n30]
  have step : reg (frequencyEntry x) j = reg x j := by
    simp [frequencyEntry,op9,op10,op11,op12,op13,reg,RegFile.read,RegFile.write,n0,n16,n30]
  -- Each equality is checked on an arbitrary input state. Rewriting these
  -- projections avoids expanding all sixteen nested register files at once.
  have loads (a : State) : reg (op16 (op15 (op14 a))) j = reg a j := by
    simp [op16, op15, op14, reg, RegFile.read, RegFile.write, n9, n10, n11]
  have scale (a : State) : reg (op19 (op18 (op17 a))) j = reg a j := by
    simp [op19, op18, op17, reg, RegFile.read, RegFile.write, n12, n13]
  have divide (a : State) : reg (op23 (op22 (op21 (op20 a)))) j = reg a j := by
    simp [op23, op22, op21, op20, reg, RegFile.read, RegFile.write, n11, n12]
  have store (a : State) : reg (op26 (op25 (op24 a))) j = reg a j := by
    simp [op26, op25, op24, reg, RegFile.read, RegFile.write, n0, n9]
  have restore (a : State) : reg (op29 (op28 (op27 a))) j = reg a j := by
    simp [op29, op28, op27, reg, RegFile.read, RegFile.write, n29, n30]
  rw [doneState, restore, store, divide, scale, loads]
  exact h'.trans (step.trans (h.trans pass))

theorem finishFrame (e : Loaded l p s) {r : Reading} (ok : Valid r) {x v : State}
    (first : Reply .counter p (counterEntry s) r.ticks x)
    (ready₁ : Native .counter p (counterEntry s))
    (reply : Reply .frequency p (frequencyEntry x) r.frequency v)
    (ready : Native .frequency p (frequencyEntry x)) (fm : Frame p s.mem v.mem) :
    ∃ t, Segment (engine p) p v (tailPlan p .arm) t ∧ model.Post p s r t ∧ Frame p s.mem t.mem := by
  let f := p.frame .arm
  obtain ⟨ticks,freq⟩ := values e first ready₁ reply ready
  let t1 := op14 v
  let t2 := op15 t1
  let t3 := op16 t2
  let t4 := op17 t3
  let t5 := op18 t4
  let t6 := op19 t5
  let t7 := op20 t6
  -- A cut here bounds kernel reduction of the nested state updates.
  obtain ⟨t8, cut⟩ : ∃ a, op21 t7 = a := ⟨_, rfl⟩
  have mem8 : t8.mem = v.mem := by rw [← cut]; rfl
  have sp8 : t8.sp = v.sp := by rw [← cut]; rfl
  have live8 : t8.status = .Running := by rw [← cut]; exact reply.live
  have fm8 : Frame p s.mem t8.mem := mem8.symm ▸ fm
  let t9 := op22 t8
  let t10 := op23 t9
  let t11 := op24 t10
  let t12 := op25 t11
  let t13 := op26 t12
  let t14 := op27 t13
  let t15 := op28 t14
  let t16 := op29 t15
  have start : v.pc = plus p.entry 32 := reply.pc.trans ready.2.2.2.1
  have frameSp0 : v.sp = f := reply.sp.trans ready.2.1
  have frameSp1 : t1.sp = f := frameSp0
  have frameSp10 : t10.sp = f := sp8.trans frameSp0
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod v
    (by rw [frameSp0];exact alignedFrame e.geometry)
  have rd0 : v.mem.canRead v.sp 8 = true := by
    rw [frameSp0];exact fm.readable _ _ (e.stackRead _ _ (bufferRoom .counter e.geometry))
  have rd1 : v.mem.canRead (v.sp+8) 8 = true := by
    rw [frameSp0];exact fm.readable _ _ (e.stackRead _ _ (bufferRoom .frequency e.geometry))
  have rd10 : t8.mem.canRead (t8.sp+16) 8 = true := by
    rw [mem8, sp8]
    rw [frameSp0];exact fm.readable _ _ (e.stackRead _ _ (e.geometry.room 16 8 (by decide) (by decide)))
  obtain ⟨ptr,fp,lr⟩ := savedWords e first reply
  have outPtr : t11.regs.read 9#5 = p.output := by
    change t8.mem.read64 (t8.sp+16) = _
    rw [mem8,sp8]
    rw [frameSp0];exact ptr
  have outEq : reg t11 9 = p.output := outPtr
  have data : reg t11 11 = result r := by
    have value := compute v ok ticks freq
    change reg (op23 (op22 (op21 t7))) 11 = _ at value
    rw [cut] at value
    exact value
  have writable : t11.mem.canWrite (reg t11 9) 8 = true := by
    rw [outEq,MemoryFrame.writeable (show Frame p s.mem t11.mem from fm8)]
    exact e.writable
  have store : t14.mem = v.mem.write64 p.output (result r) := by
    change t8.mem.write64 (reg t11 9) (reg t11 11) = _
    rw [mem8,outEq,data]
  have outFr : MemoryFrame p.outSlot.Contains v.mem t14.mem := by
    rw [store]
    exact MemoryFrame.word _ _ _ fun _ h => offset_in e.geometry.outValid
      (show inside p.outSlot p.output 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) h
  have after := fm.trans (outFr.weaken (fun _ h => .inr h))
  have top : v.sp+32 = p.sp-16 := by
    rw [frameSp0];change p.sp-48+32 = p.sp-16;bv_omega
  have restoreSp : t14.sp = p.sp-16 := by
    change t8.sp+32 = _
    rw [sp8,top]
  obtain ⟨aligned,g1,g2⟩ := reloadGrants (t := t14) e after restoreSp
  obtain ⟨keepfp,keeplr⟩ := outputRestores (s := s) e.geometry outFr fp lr
  rw [← restoreSp] at keepfp keeplr
  have preserved : Preserved s t16 := by
    have done : doneState v = t16 := by
      unfold doneState
      rw [cut]
    rw [← done]
    apply keep first reply
    rw [done]
    exact keepfp
  have donePC : t16.pc = p.ret := keeplr
  refine ⟨t16,?_,⟨donePC,⟨live8,donePC.trans e.ret.symm,?_,funext after.perm,
    preserved⟩,rfl,?_,after.outside⟩,after⟩
  rotate_left
  · change t8.sp+32+16 = s.sp
    rw [sp8,top,e.sp];bv_omega
  · change t14.mem.read64 p.output = result r
    rw [store,Quic.StreamCredit.ARM64.read64_write64]
  have pc0 : v.pc = plus p.entry 32 := by
    exact start
  have ev0 : observe v (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 0)) = ⟨plus p.entry 32,4,[(.read,f,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc0,BitVec.sub_eq_add_neg,frameSp0]
  have pc1 : t1.pc = plus p.entry 36 := by
    change v.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 8)) = ⟨plus p.entry 36,4,[(.read,f+8,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc1,BitVec.sub_eq_add_neg,frameSp1]
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc2 .W64 .UDIV (.gpr 11) (.gpr 9) (.gpr 10)) = ⟨plus p.entry 40,4,[]⟩ := by
    simp only [observe,pc2]
  have pc3 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.dataProc3 .W64 .MSUB (.gpr 12) (.gpr 11) (.gpr 10) (.gpr 9)) = ⟨plus p.entry 44,4,[]⟩ := by
    simp only [observe,pc3]
  have pc4 : t4.pc = plus p.entry 48 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 13) 16960 0) = ⟨plus p.entry 48,4,[]⟩ := by
    simp only [observe,pc4]
  have pc5 : t5.pc = plus p.entry 52 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W64 .MOVK (.gpr 13) 15 16) = ⟨plus p.entry 52,4,[]⟩ := by
    simp only [observe,pc5]
  have pc6 : t6.pc = plus p.entry 56 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.dataProc3 .W64 .MADD (.gpr 11) (.gpr 11) (.gpr 13) .xzr) = ⟨plus p.entry 56,4,[]⟩ := by
    simp only [observe,pc6]
  have pc7 : t7.pc = plus p.entry 60 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 13) .xzr) = ⟨plus p.entry 60,4,[]⟩ := by
    simp only [observe,pc7]
  have pc8 : t8.pc = plus p.entry 64 := by
    rw [← cut]
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.dataProc2 .W64 .UDIV (.gpr 12) (.gpr 12) (.gpr 10)) = ⟨plus p.entry 64,4,[]⟩ := by
    simp only [observe,pc8]
  have pc9 : t9.pc = plus p.entry 68 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have ev9 : observe t9 (.addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 12) .LSL 0) = ⟨plus p.entry 68,4,[]⟩ := by
    simp only [observe,pc9]
  have pc10 : t10.pc = plus p.entry 72 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have ev10 : observe t10 (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16)) = ⟨plus p.entry 72,4,[(.read,f+16,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc10,BitVec.sub_eq_add_neg,frameSp10]
  have pc11 : t11.pc = plus p.entry 76 := by
    change t10.pc+4 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have ev11 : observe t11 (.str .X64 (.gpr 11) (.Offset (.gpr 9) 0)) = ⟨plus p.entry 76,4,[(.write,p.output,8)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc11,BitVec.sub_eq_add_neg,outPtr]
  have pc12 : t12.pc = plus p.entry 80 := by
    change t11.pc+4 = _
    rw [pc11];simp [plus, BitVec.add_assoc]
  have ev12 : observe t12 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 80,4,[]⟩ := by
    simp only [observe,pc12]
  have pc13 : t13.pc = plus p.entry 84 := by
    change t12.pc+4 = _
    rw [pc12];simp [plus, BitVec.add_assoc]
  have ev13 : observe t13 (.addSubImm .W64 .ADD .sp .sp 32 false) = ⟨plus p.entry 84,4,[]⟩ := by
    simp only [observe,pc13]
  have pc14 : t14.pc = plus p.entry 88 := by
    change t13.pc+4 = _
    rw [pc13];simp [plus, BitVec.add_assoc]
  have ev14 : observe t14 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) = ⟨plus p.entry 88,4,[(.read,p.sp - 16,16)]⟩ := by
    simp [observe,State.readReg64,reg,MemWidth.bytes,pc14,BitVec.sub_eq_add_neg,restoreSp]
  have pc15 : t15.pc = plus p.entry 92 := by
    change t14.pc+4 = _
    rw [pc14];simp [plus, BitVec.add_assoc]
  have ev15 : observe t15 (.ret (.gpr 30)) = ⟨plus p.entry 92,4,[]⟩ := by
    simp only [observe,pc15]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm ⟨8,by decide⟩
    (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 0)) (by rfl) pc0 reply.live ?_) ev0
  rw [op14_eq _ v al rd0]
  refine congrStep (bodyStep (t := t1) e fm ⟨9,by decide⟩
    (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 8)) (by rfl) pc1 reply.live ?_) ev1
  rw [op15_eq _ t1 al rd1]
  refine congrStep (bodyStep (t := t2) e fm ⟨10,by decide⟩
    (.dataProc2 .W64 .UDIV (.gpr 11) (.gpr 9) (.gpr 10)) (by rfl) pc2 reply.live ?_) ev2
  rw [op16_eq _ t2]
  refine congrStep (bodyStep (t := t3) e fm ⟨11,by decide⟩
    (.dataProc3 .W64 .MSUB (.gpr 12) (.gpr 11) (.gpr 10) (.gpr 9)) (by rfl) pc3 reply.live ?_) ev3
  rw [op17_eq _ t3]
  refine congrStep (bodyStep (t := t4) e fm ⟨12,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 13) 16960 0) (by rfl) pc4 reply.live ?_) ev4
  rw [op18_eq _ t4]
  refine congrStep (bodyStep (t := t5) e fm ⟨13,by decide⟩
    (.moveWide .W64 .MOVK (.gpr 13) 15 16) (by rfl) pc5 reply.live ?_) ev5
  rw [op19_eq _ t5]
  refine congrStep (bodyStep (t := t6) e fm ⟨14,by decide⟩
    (.dataProc3 .W64 .MADD (.gpr 11) (.gpr 11) (.gpr 13) .xzr) (by rfl) pc6 reply.live ?_) ev6
  rw [op20_eq _ t6]
  refine congrStep (bodyStep (t := t7) e fm ⟨15,by decide⟩
    (.dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 13) .xzr) (by rfl) pc7 reply.live ?_) ev7
  rw [op21_eq _ t7, cut]
  refine congrStep (bodyStep (t := t8) e fm8 ⟨16,by decide⟩
    (.dataProc2 .W64 .UDIV (.gpr 12) (.gpr 12) (.gpr 10)) (by rfl) pc8 live8 ?_) ev8
  rw [op22_eq _ t8]
  refine congrStep (bodyStep (t := t9) e fm8 ⟨17,by decide⟩
    (.addSubShift .W64 .ADD (.gpr 11) (.gpr 11) (.gpr 12) .LSL 0) (by rfl) pc9 live8 ?_) ev9
  rw [op23_eq _ t9]
  refine congrStep (bodyStep (t := t10) e fm8 ⟨18,by decide⟩
    (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 16)) (by rfl) pc10 live8 ?_) ev10
  rw [op24_eq _ t10 (show t8.spAligned = true by unfold State.spAligned; rw [sp8]; exact al) rd10]
  refine congrStep (bodyStep (t := t11) e fm8 ⟨19,by decide⟩
    (.str .X64 (.gpr 11) (.Offset (.gpr 9) 0)) (by rfl) pc11 live8 ?_) ev11
  rw [op25_eq _ t11 writable]
  refine congrStep (bodyStep (t := t12) e after ⟨20,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc12 live8 ?_) ev12
  rw [op26_eq _ t12]
  refine congrStep (bodyStep (t := t13) e after ⟨21,by decide⟩
    (.addSubImm .W64 .ADD .sp .sp 32 false) (by rfl) pc13 live8 ?_) ev13
  rw [op27_eq _ t13]
  refine congrStep (bodyStep (t := t14) e after ⟨22,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) (by rfl) pc14 live8 ?_) ev14
  rw [op28_eq _ t14 aligned g1 g2]
  refine congrStep (bodyStep (t := t15) e after ⟨23,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc15 live8 ?_) ev15
  rw [op29_eq _ t15]
  exact .stop _ (.inl donePC)

theorem finish (e : Loaded l p s) {r : Reading} (ok : Valid r) {x v : State}
    (first : Reply .counter p (counterEntry s) r.ticks x)
    (ready₁ : Native .counter p (counterEntry s))
    (reply : Reply .frequency p (frequencyEntry x) r.frequency v)
    (ready : Native .frequency p (frequencyEntry x)) (fm : Frame p s.mem v.mem) :
    ∃ t, Segment (engine p) p v (tailPlan p .arm) t ∧ model.Post p s r t := by
  obtain ⟨t,path,post,_⟩ := finishFrame e ok first ready₁ reply ready fm
  exact ⟨t,path,post⟩

theorem runFrame (e : Loaded l p s) (h) (run : model.Run p s h t) :
    Frame p s.mem t.mem := by
  obtain ⟨ok,w,v,x,y,pre,_,counter,mid,_,freq,tail,_⟩ := run
  obtain ⟨a,_,ready₁,fr₁⟩ := counterPath e
  obtain ⟨_,rfl⟩ := pre.unique a
  have first : Reply .counter p (counterEntry s) h.sample.ticks v := counter
  obtain ⟨b,_,ready₂,fr₂⟩ := frequencyPath e first ready₁ (fr₁.trans (replyFrame first))
  obtain ⟨_,rfl⟩ := mid.unique b
  have second : Reply .frequency p (frequencyEntry v) h.sample.frequency y := freq
  obtain ⟨z,path,_,frame⟩ := finishFrame e ok first ready₁ second ready₂ (fr₂.trans (replyFrame second))
  obtain ⟨_,rfl⟩ := tail.unique path
  exact frame

end Quic.ShellNow.ARM64
