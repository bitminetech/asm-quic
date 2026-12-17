import Proofs.QuicShellCloseARM64Clear

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem finish_linux {l : Load .linuxArm} (e : Loaded .linux l p s)
    (w : Resources) (bound : w.sockets.length ≤ 4) :
    (model .linux).Finish p w s (LoopState .linux p s w.sockets.length) := by
  constructor
  intro u h
  have g := e.geometry
  have stable := h.toStable
  have atExit : u.pc = plus p.entry 72 := h.pc
  have sp : u.sp = p.sp-96 := by simpa [profile,Key.frame,frameSize] using stable.sp
  have permit : u.mem.canWrite (reg u 19+8) 8 = true := by
    rw [h.ctx, MemoryFrame.writeable stable.broad]
    exact e.contextWrite _ _ (contextCount g)
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [stable.sp];exact alignedFrame g)
  have pc0 : u.pc = plus p.entry 72 := atExit
  let t1 := opf900067f u
  have ev0 : observe u (.str .X64 .xzr (.Offset (.gpr 19) 8)) = ⟨plus p.entry 72,4,Operand.data .linuxArm p 0 (.count .write 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> exact h.ctx
  have pc1 : t1.pc = plus p.entry 76 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t2 := opd2800000 t1
  have cleared : Cleared .linux p s u w.sockets.length t2 := by
    apply clearCount g bound stable
    change u.mem.write64 (reg u 19+8) 0 = _
    rw [h.ctx]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 76,4,Operand.data .linuxArm p 0 .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pc2 : t2.pc = plus p.entry 80 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.sp = p.sp-96 := sp
  have addr10 : t2.sp+80 = cell .linux p 10 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant10 : t2.mem.canRead (t2.sp+80) 8 = true :=
    Cleared.grant e cleared (by decide) addr10
  have restore10 : t2.mem.read64 (t2.sp+80) = reg s 27 := by
    rw [addr10];exact cleared.stored 10 (by decide)
  have addr11 : t2.sp+80+8 = cell .linux p 11 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant11 : t2.mem.canRead (t2.sp+80+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr11
  have restore11 : t2.mem.read64 (t2.sp+80+8) = reg s 28 := by
    rw [addr11];exact cleared.stored 11 (by decide)
  let t3 : State := {t2 with regs := (t2.regs.write 27 (reg s 27)).write 28 (reg s 28), pc := t2.pc+4}
  have step2 : opa94573fb t2 = t3 := by
    rw [opa94573fb,restore10,restore11] <;> rfl
  have ev2 : observe t2 (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 80,4,Operand.data .linuxArm p 0 (.frame .read 80 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,sp2,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc3 : t3.pc = plus p.entry 84 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.sp = p.sp-96 := sp
  have addr8 : t3.sp+64 = cell .linux p 8 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant8 : t3.mem.canRead (t3.sp+64) 8 = true :=
    Cleared.grant e cleared (by decide) addr8
  have restore8 : t3.mem.read64 (t3.sp+64) = reg s 25 := by
    rw [addr8];exact cleared.stored 8 (by decide)
  have addr9 : t3.sp+64+8 = cell .linux p 9 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant9 : t3.mem.canRead (t3.sp+64+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr9
  have restore9 : t3.mem.read64 (t3.sp+64+8) = reg s 26 := by
    rw [addr9];exact cleared.stored 9 (by decide)
  let t4 : State := {t2 with regs := (t3.regs.write 25 (reg s 25)).write 26 (reg s 26), pc := t3.pc+4}
  have step3 : opa9446bf9 t3 = t4 := by
    rw [opa9446bf9,restore8,restore9] <;> rfl
  have ev3 : observe t3 (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 84,4,Operand.data .linuxArm p 0 (.frame .read 64 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,sp3,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc4 : t4.pc = plus p.entry 88 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.sp = p.sp-96 := sp
  have addr6 : t4.sp+48 = cell .linux p 6 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant6 : t4.mem.canRead (t4.sp+48) 8 = true :=
    Cleared.grant e cleared (by decide) addr6
  have restore6 : t4.mem.read64 (t4.sp+48) = reg s 23 := by
    rw [addr6];exact cleared.stored 6 (by decide)
  have addr7 : t4.sp+48+8 = cell .linux p 7 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant7 : t4.mem.canRead (t4.sp+48+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr7
  have restore7 : t4.mem.read64 (t4.sp+48+8) = reg s 24 := by
    rw [addr7];exact cleared.stored 7 (by decide)
  let t5 : State := {t2 with regs := (t4.regs.write 23 (reg s 23)).write 24 (reg s 24), pc := t4.pc+4}
  have step4 : opa94363f7 t4 = t5 := by
    rw [opa94363f7,restore6,restore7] <;> rfl
  have ev4 : observe t4 (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 88,4,Operand.data .linuxArm p 0 (.frame .read 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,sp4,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc5 : t5.pc = plus p.entry 92 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.sp = p.sp-96 := sp
  have addr4 : t5.sp+32 = cell .linux p 4 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant4 : t5.mem.canRead (t5.sp+32) 8 = true :=
    Cleared.grant e cleared (by decide) addr4
  have restore4 : t5.mem.read64 (t5.sp+32) = reg s 21 := by
    rw [addr4];exact cleared.stored 4 (by decide)
  have addr5 : t5.sp+32+8 = cell .linux p 5 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant5 : t5.mem.canRead (t5.sp+32+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr5
  have restore5 : t5.mem.read64 (t5.sp+32+8) = reg s 22 := by
    rw [addr5];exact cleared.stored 5 (by decide)
  let t6 : State := {t2 with regs := (t5.regs.write 21 (reg s 21)).write 22 (reg s 22), pc := t5.pc+4}
  have step5 : opa9425bf5 t5 = t6 := by
    rw [opa9425bf5,restore4,restore5] <;> rfl
  have ev5 : observe t5 (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 92,4,Operand.data .linuxArm p 0 (.frame .read 32 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,sp5,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc6 : t6.pc = plus p.entry 96 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.sp = p.sp-96 := sp
  have addr2 : t6.sp+16 = cell .linux p 2 := by
    rw [sp6]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant2 : t6.mem.canRead (t6.sp+16) 8 = true :=
    Cleared.grant e cleared (by decide) addr2
  have restore2 : t6.mem.read64 (t6.sp+16) = reg s 19 := by
    rw [addr2];exact cleared.stored 2 (by decide)
  have addr3 : t6.sp+16+8 = cell .linux p 3 := by
    rw [sp6]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant3 : t6.mem.canRead (t6.sp+16+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr3
  have restore3 : t6.mem.read64 (t6.sp+16+8) = reg s 20 := by
    rw [addr3];exact cleared.stored 3 (by decide)
  let t7 : State := {t2 with regs := (t6.regs.write 19 (reg s 19)).write 20 (reg s 20), pc := t6.pc+4}
  have step6 : opa94153f3 t6 = t7 := by
    rw [opa94153f3,restore2,restore3] <;> rfl
  have ev6 : observe t6 (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 96,4,Operand.data .linuxArm p 0 (.frame .read 16 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,sp6,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc7 : t7.pc = plus p.entry 100 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have sp7 : t7.sp = p.sp-96 := sp
  have addr0 : t7.sp = cell .linux p 0 := by
    rw [sp7]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant0 : t7.mem.canRead (t7.sp) 8 = true :=
    Cleared.grant e cleared (by decide) addr0
  have restore0 : t7.mem.read64 (t7.sp) = reg s 29 := by
    rw [addr0];exact cleared.stored 0 (by decide)
  have addr1 : t7.sp+8 = cell .linux p 1 := by
    rw [sp7]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant1 : t7.mem.canRead (t7.sp+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr1
  have restore1 : t7.mem.read64 (t7.sp+8) = reg s 30 := by
    rw [addr1];exact cleared.stored 1 (by decide)
  let t8 : State := {t2 with regs := (t7.regs.write 29 (reg s 29)).write 30 (reg s 30), pc := t7.pc+4, sp := u.sp+96}
  have step7 : opa8c67bfd t7 = t8 := by
    rw [opa8c67bfd,restore0,restore1] <;> rfl
  have ev7 : observe t7 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) = ⟨plus p.entry 100,4,Operand.data .linuxArm p 0 (.frame .read 0 16)⟩ := by
    simp [observe,pc7,Operand.data,State.readReg64,MemWidth.bytes,sp7,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc8 : t8.pc = plus p.entry 104 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t9 : State := {t2 with regs := t8.regs, pc := reg t8 30, sp := u.sp+96}
  have step8 : opd65f03c0 t8 = t9 := by
    rw [opd65f03c0] <;> rfl
  have ev8 : observe t8 (.ret (.gpr 30)) = ⟨plus p.entry 104,4,Operand.data .linuxArm p 0 .none⟩ := by
    simp only [observe,pc8,Operand.data]
  refine ⟨t9,?_,?_⟩
  rotate_left
  · have back : t9.pc = p.ret := e.ret
    have top : t9.sp = s.sp := by
      change u.sp+96 = _
      rw [sp,e.sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have keep : Preserved s t9 :=
      ⟨restored _ _ stable.x18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,stable.vec,stable.tp⟩
    exact ⟨congrArg some back,⟨stable.live,back.trans e.ret.symm,top,
      funext cleared.frame.perm,keep⟩,cleared.frame.outside,rfl,congrArg some cleared.reset,
      ⟨cleared.kept.header,cleared.kept.descriptor,cleared.kept.earlier⟩⟩
  refine congrStep (bodyStep (t := u) e stable.broad ⟨18,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 19) 8)) (by rfl) pc0 stable.live (by intro h;cases h) ?_) ev0
  rw [opf900067f_eq _ u permit]
  refine congrStep (bodyStep (t := t1) e cleared.broad ⟨19,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc1 stable.live (by intro h;cases h) ?_) ev1
  rw [opd2800000_eq _ t1]
  refine congrStep (bodyStep (t := t2) e cleared.broad ⟨20,by decide⟩
    (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc2 stable.live (by intro h;cases h) ?_) ev2
  rw [opa94573fb_eq _ t2 align grant10 grant11,step2]
  refine congrStep (bodyStep (t := t3) e cleared.broad ⟨21,by decide⟩
    (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc3 stable.live (by intro h;cases h) ?_) ev3
  rw [opa9446bf9_eq _ t3 align grant8 grant9,step3]
  refine congrStep (bodyStep (t := t4) e cleared.broad ⟨22,by decide⟩
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 stable.live (by intro h;cases h) ?_) ev4
  rw [opa94363f7_eq _ t4 align grant6 grant7,step4]
  refine congrStep (bodyStep (t := t5) e cleared.broad ⟨23,by decide⟩
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc5 stable.live (by intro h;cases h) ?_) ev5
  rw [opa9425bf5_eq _ t5 align grant4 grant5,step5]
  refine congrStep (bodyStep (t := t6) e cleared.broad ⟨24,by decide⟩
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc6 stable.live (by intro h;cases h) ?_) ev6
  rw [opa94153f3_eq _ t6 align grant2 grant3,step6]
  refine congrStep (bodyStep (t := t7) e cleared.broad ⟨25,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) (by rfl) pc7 stable.live (by intro h;cases h) ?_) ev7
  rw [opa8c67bfd_eq _ t7 align grant0 grant1,step7]
  refine congrStep (bodyStep (t := t8) e cleared.broad ⟨26,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc8 stable.live (by intro h;cases h) ?_) ev8
  rw [opd65f03c0_eq _ t8,step8]
  exact .nil _

theorem finish_macos {l : Load .macosArm} (e : Loaded .macos l p s)
    (w : Resources) (bound : w.sockets.length ≤ 4) :
    (model .macos).Finish p w s (LoopState .macos p s w.sockets.length) := by
  constructor
  intro u h
  have g := e.geometry
  have stable := h.toStable
  have atExit : u.pc = plus p.entry 68 := h.pc
  have sp : u.sp = p.sp-96 := by simpa [profile,Key.frame,frameSize] using stable.sp
  have permit : u.mem.canWrite (reg u 19+8) 8 = true := by
    rw [h.ctx, MemoryFrame.writeable stable.broad]
    exact e.contextWrite _ _ (contextCount g)
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [stable.sp];exact alignedFrame g)
  have pc0 : u.pc = plus p.entry 68 := atExit
  let t1 := opf900067f u
  have ev0 : observe u (.str .X64 .xzr (.Offset (.gpr 19) 8)) = ⟨plus p.entry 68,4,Operand.data .macosArm p 0 (.count .write 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> exact h.ctx
  have pc1 : t1.pc = plus p.entry 72 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t2 := opd2800000 t1
  have cleared : Cleared .macos p s u w.sockets.length t2 := by
    apply clearCount g bound stable
    change u.mem.write64 (reg u 19+8) 0 = _
    rw [h.ctx]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 72,4,Operand.data .macosArm p 0 .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pc2 : t2.pc = plus p.entry 76 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.sp = p.sp-96 := sp
  have addr10 : t2.sp+80 = cell .macos p 10 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant10 : t2.mem.canRead (t2.sp+80) 8 = true :=
    Cleared.grant e cleared (by decide) addr10
  have restore10 : t2.mem.read64 (t2.sp+80) = reg s 27 := by
    rw [addr10];exact cleared.stored 10 (by decide)
  have addr11 : t2.sp+80+8 = cell .macos p 11 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant11 : t2.mem.canRead (t2.sp+80+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr11
  have restore11 : t2.mem.read64 (t2.sp+80+8) = reg s 28 := by
    rw [addr11];exact cleared.stored 11 (by decide)
  let t3 : State := {t2 with regs := (t2.regs.write 27 (reg s 27)).write 28 (reg s 28), pc := t2.pc+4}
  have step2 : opa94573fb t2 = t3 := by
    rw [opa94573fb,restore10,restore11] <;> rfl
  have ev2 : observe t2 (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 76,4,Operand.data .macosArm p 0 (.frame .read 80 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,sp2,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc3 : t3.pc = plus p.entry 80 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.sp = p.sp-96 := sp
  have addr8 : t3.sp+64 = cell .macos p 8 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant8 : t3.mem.canRead (t3.sp+64) 8 = true :=
    Cleared.grant e cleared (by decide) addr8
  have restore8 : t3.mem.read64 (t3.sp+64) = reg s 25 := by
    rw [addr8];exact cleared.stored 8 (by decide)
  have addr9 : t3.sp+64+8 = cell .macos p 9 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant9 : t3.mem.canRead (t3.sp+64+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr9
  have restore9 : t3.mem.read64 (t3.sp+64+8) = reg s 26 := by
    rw [addr9];exact cleared.stored 9 (by decide)
  let t4 : State := {t2 with regs := (t3.regs.write 25 (reg s 25)).write 26 (reg s 26), pc := t3.pc+4}
  have step3 : opa9446bf9 t3 = t4 := by
    rw [opa9446bf9,restore8,restore9] <;> rfl
  have ev3 : observe t3 (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 80,4,Operand.data .macosArm p 0 (.frame .read 64 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,sp3,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc4 : t4.pc = plus p.entry 84 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.sp = p.sp-96 := sp
  have addr6 : t4.sp+48 = cell .macos p 6 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant6 : t4.mem.canRead (t4.sp+48) 8 = true :=
    Cleared.grant e cleared (by decide) addr6
  have restore6 : t4.mem.read64 (t4.sp+48) = reg s 23 := by
    rw [addr6];exact cleared.stored 6 (by decide)
  have addr7 : t4.sp+48+8 = cell .macos p 7 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant7 : t4.mem.canRead (t4.sp+48+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr7
  have restore7 : t4.mem.read64 (t4.sp+48+8) = reg s 24 := by
    rw [addr7];exact cleared.stored 7 (by decide)
  let t5 : State := {t2 with regs := (t4.regs.write 23 (reg s 23)).write 24 (reg s 24), pc := t4.pc+4}
  have step4 : opa94363f7 t4 = t5 := by
    rw [opa94363f7,restore6,restore7] <;> rfl
  have ev4 : observe t4 (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 84,4,Operand.data .macosArm p 0 (.frame .read 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,sp4,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc5 : t5.pc = plus p.entry 88 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.sp = p.sp-96 := sp
  have addr4 : t5.sp+32 = cell .macos p 4 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant4 : t5.mem.canRead (t5.sp+32) 8 = true :=
    Cleared.grant e cleared (by decide) addr4
  have restore4 : t5.mem.read64 (t5.sp+32) = reg s 21 := by
    rw [addr4];exact cleared.stored 4 (by decide)
  have addr5 : t5.sp+32+8 = cell .macos p 5 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant5 : t5.mem.canRead (t5.sp+32+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr5
  have restore5 : t5.mem.read64 (t5.sp+32+8) = reg s 22 := by
    rw [addr5];exact cleared.stored 5 (by decide)
  let t6 : State := {t2 with regs := (t5.regs.write 21 (reg s 21)).write 22 (reg s 22), pc := t5.pc+4}
  have step5 : opa9425bf5 t5 = t6 := by
    rw [opa9425bf5,restore4,restore5] <;> rfl
  have ev5 : observe t5 (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 88,4,Operand.data .macosArm p 0 (.frame .read 32 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,sp5,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc6 : t6.pc = plus p.entry 92 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.sp = p.sp-96 := sp
  have addr2 : t6.sp+16 = cell .macos p 2 := by
    rw [sp6]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant2 : t6.mem.canRead (t6.sp+16) 8 = true :=
    Cleared.grant e cleared (by decide) addr2
  have restore2 : t6.mem.read64 (t6.sp+16) = reg s 19 := by
    rw [addr2];exact cleared.stored 2 (by decide)
  have addr3 : t6.sp+16+8 = cell .macos p 3 := by
    rw [sp6]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant3 : t6.mem.canRead (t6.sp+16+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr3
  have restore3 : t6.mem.read64 (t6.sp+16+8) = reg s 20 := by
    rw [addr3];exact cleared.stored 3 (by decide)
  let t7 : State := {t2 with regs := (t6.regs.write 19 (reg s 19)).write 20 (reg s 20), pc := t6.pc+4}
  have step6 : opa94153f3 t6 = t7 := by
    rw [opa94153f3,restore2,restore3] <;> rfl
  have ev6 : observe t6 (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 92,4,Operand.data .macosArm p 0 (.frame .read 16 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,sp6,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc7 : t7.pc = plus p.entry 96 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have sp7 : t7.sp = p.sp-96 := sp
  have addr0 : t7.sp = cell .macos p 0 := by
    rw [sp7]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant0 : t7.mem.canRead (t7.sp) 8 = true :=
    Cleared.grant e cleared (by decide) addr0
  have restore0 : t7.mem.read64 (t7.sp) = reg s 29 := by
    rw [addr0];exact cleared.stored 0 (by decide)
  have addr1 : t7.sp+8 = cell .macos p 1 := by
    rw [sp7]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant1 : t7.mem.canRead (t7.sp+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr1
  have restore1 : t7.mem.read64 (t7.sp+8) = reg s 30 := by
    rw [addr1];exact cleared.stored 1 (by decide)
  let t8 : State := {t2 with regs := (t7.regs.write 29 (reg s 29)).write 30 (reg s 30), pc := t7.pc+4, sp := u.sp+96}
  have step7 : opa8c67bfd t7 = t8 := by
    rw [opa8c67bfd,restore0,restore1] <;> rfl
  have ev7 : observe t7 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) = ⟨plus p.entry 96,4,Operand.data .macosArm p 0 (.frame .read 0 16)⟩ := by
    simp [observe,pc7,Operand.data,State.readReg64,MemWidth.bytes,sp7,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc8 : t8.pc = plus p.entry 100 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t9 : State := {t2 with regs := t8.regs, pc := reg t8 30, sp := u.sp+96}
  have step8 : opd65f03c0 t8 = t9 := by
    rw [opd65f03c0] <;> rfl
  have ev8 : observe t8 (.ret (.gpr 30)) = ⟨plus p.entry 100,4,Operand.data .macosArm p 0 .none⟩ := by
    simp only [observe,pc8,Operand.data]
  refine ⟨t9,?_,?_⟩
  rotate_left
  · have back : t9.pc = p.ret := e.ret
    have top : t9.sp = s.sp := by
      change u.sp+96 = _
      rw [sp,e.sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have keep : Preserved s t9 :=
      ⟨restored _ _ stable.x18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,stable.vec,stable.tp⟩
    exact ⟨congrArg some back,⟨stable.live,back.trans e.ret.symm,top,
      funext cleared.frame.perm,keep⟩,cleared.frame.outside,rfl,congrArg some cleared.reset,
      ⟨cleared.kept.header,cleared.kept.descriptor,cleared.kept.earlier⟩⟩
  refine congrStep (bodyStep (t := u) e stable.broad ⟨17,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 19) 8)) (by rfl) pc0 stable.live (by intro h;cases h) ?_) ev0
  rw [opf900067f_eq _ u permit]
  refine congrStep (bodyStep (t := t1) e cleared.broad ⟨18,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc1 stable.live (by intro h;cases h) ?_) ev1
  rw [opd2800000_eq _ t1]
  refine congrStep (bodyStep (t := t2) e cleared.broad ⟨19,by decide⟩
    (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc2 stable.live (by intro h;cases h) ?_) ev2
  rw [opa94573fb_eq _ t2 align grant10 grant11,step2]
  refine congrStep (bodyStep (t := t3) e cleared.broad ⟨20,by decide⟩
    (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc3 stable.live (by intro h;cases h) ?_) ev3
  rw [opa9446bf9_eq _ t3 align grant8 grant9,step3]
  refine congrStep (bodyStep (t := t4) e cleared.broad ⟨21,by decide⟩
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 stable.live (by intro h;cases h) ?_) ev4
  rw [opa94363f7_eq _ t4 align grant6 grant7,step4]
  refine congrStep (bodyStep (t := t5) e cleared.broad ⟨22,by decide⟩
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc5 stable.live (by intro h;cases h) ?_) ev5
  rw [opa9425bf5_eq _ t5 align grant4 grant5,step5]
  refine congrStep (bodyStep (t := t6) e cleared.broad ⟨23,by decide⟩
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc6 stable.live (by intro h;cases h) ?_) ev6
  rw [opa94153f3_eq _ t6 align grant2 grant3,step6]
  refine congrStep (bodyStep (t := t7) e cleared.broad ⟨24,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) (by rfl) pc7 stable.live (by intro h;cases h) ?_) ev7
  rw [opa8c67bfd_eq _ t7 align grant0 grant1,step7]
  refine congrStep (bodyStep (t := t8) e cleared.broad ⟨25,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc8 stable.live (by intro h;cases h) ?_) ev8
  rw [opd65f03c0_eq _ t8,step8]
  exact .nil _

theorem finish_windows {l : Load .windowsArm} (e : Loaded .windows l p s)
    (w : Resources) (bound : w.sockets.length ≤ 4) :
    (model .windows).Finish p w s (LoopState .windows p s w.sockets.length) := by
  constructor
  intro u h
  have g := e.geometry
  have stable := h.toStable
  have atExit : u.pc = plus p.entry 76 := h.pc
  have sp : u.sp = p.sp-96 := by simpa [profile,Key.frame,frameSize] using stable.sp
  have permit : u.mem.canWrite (reg u 19+8) 8 = true := by
    rw [h.ctx, MemoryFrame.writeable stable.broad]
    exact e.contextWrite _ _ (contextCount g)
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [stable.sp];exact alignedFrame g)
  have pc0 : u.pc = plus p.entry 76 := atExit
  let t1 := opf900067f u
  have ev0 : observe u (.str .X64 .xzr (.Offset (.gpr 19) 8)) = ⟨plus p.entry 76,4,Operand.data .windowsArm p 0 (.count .write 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> exact h.ctx
  have pc1 : t1.pc = plus p.entry 80 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t2 := opd2800000 t1
  have cleared : Cleared .windows p s u w.sockets.length t2 := by
    apply clearCount g bound stable
    change u.mem.write64 (reg u 19+8) 0 = _
    rw [h.ctx]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 80,4,Operand.data .windowsArm p 0 .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pc2 : t2.pc = plus p.entry 84 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.sp = p.sp-96 := sp
  have addr10 : t2.sp+80 = cell .windows p 10 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant10 : t2.mem.canRead (t2.sp+80) 8 = true :=
    Cleared.grant e cleared (by decide) addr10
  have restore10 : t2.mem.read64 (t2.sp+80) = reg s 27 := by
    rw [addr10];exact cleared.stored 10 (by decide)
  have addr11 : t2.sp+80+8 = cell .windows p 11 := by
    rw [sp2]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant11 : t2.mem.canRead (t2.sp+80+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr11
  have restore11 : t2.mem.read64 (t2.sp+80+8) = reg s 28 := by
    rw [addr11];exact cleared.stored 11 (by decide)
  let t3 : State := {t2 with regs := (t2.regs.write 27 (reg s 27)).write 28 (reg s 28), pc := t2.pc+4}
  have step2 : opa94573fb t2 = t3 := by
    rw [opa94573fb,restore10,restore11] <;> rfl
  have ev2 : observe t2 (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 84,4,Operand.data .windowsArm p 0 (.frame .read 80 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,sp2,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc3 : t3.pc = plus p.entry 88 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.sp = p.sp-96 := sp
  have addr8 : t3.sp+64 = cell .windows p 8 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant8 : t3.mem.canRead (t3.sp+64) 8 = true :=
    Cleared.grant e cleared (by decide) addr8
  have restore8 : t3.mem.read64 (t3.sp+64) = reg s 25 := by
    rw [addr8];exact cleared.stored 8 (by decide)
  have addr9 : t3.sp+64+8 = cell .windows p 9 := by
    rw [sp3]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant9 : t3.mem.canRead (t3.sp+64+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr9
  have restore9 : t3.mem.read64 (t3.sp+64+8) = reg s 26 := by
    rw [addr9];exact cleared.stored 9 (by decide)
  let t4 : State := {t2 with regs := (t3.regs.write 25 (reg s 25)).write 26 (reg s 26), pc := t3.pc+4}
  have step3 : opa9446bf9 t3 = t4 := by
    rw [opa9446bf9,restore8,restore9] <;> rfl
  have ev3 : observe t3 (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 88,4,Operand.data .windowsArm p 0 (.frame .read 64 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,sp3,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc4 : t4.pc = plus p.entry 92 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.sp = p.sp-96 := sp
  have addr6 : t4.sp+48 = cell .windows p 6 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant6 : t4.mem.canRead (t4.sp+48) 8 = true :=
    Cleared.grant e cleared (by decide) addr6
  have restore6 : t4.mem.read64 (t4.sp+48) = reg s 23 := by
    rw [addr6];exact cleared.stored 6 (by decide)
  have addr7 : t4.sp+48+8 = cell .windows p 7 := by
    rw [sp4]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant7 : t4.mem.canRead (t4.sp+48+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr7
  have restore7 : t4.mem.read64 (t4.sp+48+8) = reg s 24 := by
    rw [addr7];exact cleared.stored 7 (by decide)
  let t5 : State := {t2 with regs := (t4.regs.write 23 (reg s 23)).write 24 (reg s 24), pc := t4.pc+4}
  have step4 : opa94363f7 t4 = t5 := by
    rw [opa94363f7,restore6,restore7] <;> rfl
  have ev4 : observe t4 (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 92,4,Operand.data .windowsArm p 0 (.frame .read 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,sp4,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc5 : t5.pc = plus p.entry 96 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.sp = p.sp-96 := sp
  have addr4 : t5.sp+32 = cell .windows p 4 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant4 : t5.mem.canRead (t5.sp+32) 8 = true :=
    Cleared.grant e cleared (by decide) addr4
  have restore4 : t5.mem.read64 (t5.sp+32) = reg s 21 := by
    rw [addr4];exact cleared.stored 4 (by decide)
  have addr5 : t5.sp+32+8 = cell .windows p 5 := by
    rw [sp5]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant5 : t5.mem.canRead (t5.sp+32+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr5
  have restore5 : t5.mem.read64 (t5.sp+32+8) = reg s 22 := by
    rw [addr5];exact cleared.stored 5 (by decide)
  let t6 : State := {t2 with regs := (t5.regs.write 21 (reg s 21)).write 22 (reg s 22), pc := t5.pc+4}
  have step5 : opa9425bf5 t5 = t6 := by
    rw [opa9425bf5,restore4,restore5] <;> rfl
  have ev5 : observe t5 (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 96,4,Operand.data .windowsArm p 0 (.frame .read 32 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,sp5,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc6 : t6.pc = plus p.entry 100 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.sp = p.sp-96 := sp
  have addr2 : t6.sp+16 = cell .windows p 2 := by
    rw [sp6]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant2 : t6.mem.canRead (t6.sp+16) 8 = true :=
    Cleared.grant e cleared (by decide) addr2
  have restore2 : t6.mem.read64 (t6.sp+16) = reg s 19 := by
    rw [addr2];exact cleared.stored 2 (by decide)
  have addr3 : t6.sp+16+8 = cell .windows p 3 := by
    rw [sp6]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant3 : t6.mem.canRead (t6.sp+16+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr3
  have restore3 : t6.mem.read64 (t6.sp+16+8) = reg s 20 := by
    rw [addr3];exact cleared.stored 3 (by decide)
  let t7 : State := {t2 with regs := (t6.regs.write 19 (reg s 19)).write 20 (reg s 20), pc := t6.pc+4}
  have step6 : opa94153f3 t6 = t7 := by
    rw [opa94153f3,restore2,restore3] <;> rfl
  have ev6 : observe t6 (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 100,4,Operand.data .windowsArm p 0 (.frame .read 16 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,sp6,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc7 : t7.pc = plus p.entry 104 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have sp7 : t7.sp = p.sp-96 := sp
  have addr0 : t7.sp = cell .windows p 0 := by
    rw [sp7]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant0 : t7.mem.canRead (t7.sp) 8 = true :=
    Cleared.grant e cleared (by decide) addr0
  have restore0 : t7.mem.read64 (t7.sp) = reg s 29 := by
    rw [addr0];exact cleared.stored 0 (by decide)
  have addr1 : t7.sp+8 = cell .windows p 1 := by
    rw [sp7]
    simp [cell,spillOffset,Key.frame,frameSize,profile,plus,BitVec.add_assoc]
  have grant1 : t7.mem.canRead (t7.sp+8) 8 = true :=
    Cleared.grant e cleared (by decide) addr1
  have restore1 : t7.mem.read64 (t7.sp+8) = reg s 30 := by
    rw [addr1];exact cleared.stored 1 (by decide)
  let t8 : State := {t2 with regs := (t7.regs.write 29 (reg s 29)).write 30 (reg s 30), pc := t7.pc+4, sp := u.sp+96}
  have step7 : opa8c67bfd t7 = t8 := by
    rw [opa8c67bfd,restore0,restore1] <;> rfl
  have ev7 : observe t7 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) = ⟨plus p.entry 104,4,Operand.data .windowsArm p 0 (.frame .read 0 16)⟩ := by
    simp [observe,pc7,Operand.data,State.readReg64,MemWidth.bytes,sp7,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have pc8 : t8.pc = plus p.entry 108 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t9 : State := {t2 with regs := t8.regs, pc := reg t8 30, sp := u.sp+96}
  have step8 : opd65f03c0 t8 = t9 := by
    rw [opd65f03c0] <;> rfl
  have ev8 : observe t8 (.ret (.gpr 30)) = ⟨plus p.entry 108,4,Operand.data .windowsArm p 0 .none⟩ := by
    simp only [observe,pc8,Operand.data]
  refine ⟨t9,?_,?_⟩
  rotate_left
  · have back : t9.pc = p.ret := e.ret
    have top : t9.sp = s.sp := by
      change u.sp+96 = _
      rw [sp,e.sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    have keep : Preserved s t9 :=
      ⟨restored _ _ stable.x18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,stable.vec,stable.tp⟩
    exact ⟨congrArg some back,⟨stable.live,back.trans e.ret.symm,top,
      funext cleared.frame.perm,keep⟩,cleared.frame.outside,rfl,congrArg some cleared.reset,
      ⟨cleared.kept.header,cleared.kept.descriptor,cleared.kept.earlier⟩⟩
  refine congrStep (bodyStep (t := u) e stable.broad ⟨19,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 19) 8)) (by rfl) pc0 stable.live (by intro h;cases h) ?_) ev0
  rw [opf900067f_eq _ u permit]
  refine congrStep (bodyStep (t := t1) e cleared.broad ⟨20,by decide⟩
    (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc1 stable.live (by intro h;cases h) ?_) ev1
  rw [opd2800000_eq _ t1]
  refine congrStep (bodyStep (t := t2) e cleared.broad ⟨21,by decide⟩
    (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc2 stable.live (by intro h;cases h) ?_) ev2
  rw [opa94573fb_eq _ t2 align grant10 grant11,step2]
  refine congrStep (bodyStep (t := t3) e cleared.broad ⟨22,by decide⟩
    (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc3 stable.live (by intro h;cases h) ?_) ev3
  rw [opa9446bf9_eq _ t3 align grant8 grant9,step3]
  refine congrStep (bodyStep (t := t4) e cleared.broad ⟨23,by decide⟩
    (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 stable.live (by intro h;cases h) ?_) ev4
  rw [opa94363f7_eq _ t4 align grant6 grant7,step4]
  refine congrStep (bodyStep (t := t5) e cleared.broad ⟨24,by decide⟩
    (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc5 stable.live (by intro h;cases h) ?_) ev5
  rw [opa9425bf5_eq _ t5 align grant4 grant5,step5]
  refine congrStep (bodyStep (t := t6) e cleared.broad ⟨25,by decide⟩
    (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc6 stable.live (by intro h;cases h) ?_) ev6
  rw [opa94153f3_eq _ t6 align grant2 grant3,step6]
  refine congrStep (bodyStep (t := t7) e cleared.broad ⟨26,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)) (by rfl) pc7 stable.live (by intro h;cases h) ?_) ev7
  rw [opa8c67bfd_eq _ t7 align grant0 grant1,step7]
  refine congrStep (bodyStep (t := t8) e cleared.broad ⟨27,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc8 stable.live (by intro h;cases h) ?_) ev8
  rw [opd65f03c0_eq _ t8,step8]
  exact .nil _


end Quic.ShellClose.ARM64
