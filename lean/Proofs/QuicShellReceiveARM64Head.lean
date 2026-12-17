import Proofs.QuicShellReceiveARM64Saved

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

theorem setup_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s) :
    ∃ t, Segment (engine .linux p env) p.ret s ((Receive.beginPlan p .linuxArm).take 8) t ∧
      Stable .linux p s t ∧ t.pc = plus p.entry 32 ∧
      reg t 19 = p.arg ∧ reg t 1 = p.list ∧ Before .linux p s.mem t.mem := by
  have g := e.geometry
  have save0 := Spills.start .linux p s
  let t1 : State := {s with
      sp := s.sp-144,
      mem := (s.mem.write64 (s.sp-144) (reg s 29)).write64 (s.sp-144+8) (reg s 30),
      pc := s.pc+4}
  have step0 : opa9b77bfd s = t1 := rfl
  have pc0 : s.pc = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := t1.mem,
      pc := t1.pc+4}
  have step1 : op910003fd t1 = t2 := rfl
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t2.mem.write64 (t2.sp+16) (reg t2 19)).write64 (t2.sp+16+8) (reg t2 20),
      pc := t2.pc+4}
  have step2 : opa90153f3 t2 = t3 := rfl
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t3.mem.write64 (t3.sp+32) (reg t3 21)).write64 (t3.sp+32+8) (reg t3 22),
      pc := t3.pc+4}
  have step3 : opa9025bf5 t3 = t4 := rfl
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t4.mem.write64 (t4.sp+48) (reg t4 23)).write64 (t4.sp+48+8) (reg t4 24),
      pc := t4.pc+4}
  have step4 : opa90363f7 t4 = t5 := rfl
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t5.mem.write64 (t5.sp+64) (reg t5 25)).write64 (t5.sp+64+8) (reg t5 26),
      pc := t5.pc+4}
  have step5 : opa9046bf9 t5 = t6 := rfl
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t6.mem.write64 (t6.sp+80) (reg t6 27)).write64 (t6.sp+80+8) (reg t6 28),
      pc := t6.pc+4}
  have step6 : opa90573fb t6 = t7 := rfl
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : State := {s with
      sp := s.sp-144,
      regs := t7.regs.write 19 (reg t7 0),
      mem := t7.mem,
      pc := t7.pc+4}
  have step7 : opaa0003f3 t7 = t8 := rfl
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have align0 : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [e.sp];simpa [profile,Quic.ShellAddress.ARM64.profile,Profile.stack] using g.align)
  have a0 : s.sp-144 = cell .linux p 0 := by
    change s.sp-144 = p.sp-144+0
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w0 : s.mem.canWrite (s.sp-144) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable save0.frame (cell .linux p 0) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 0) (by decide)))
  have save1 := Spills.push g save0 (by decide) a0
    (show reg s 29 = original s 0 from rfl)
  have a1 : s.sp-144+8 = cell .linux p 1 := by
    change s.sp-144+8 = p.sp-144+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w1 : s.mem.canWrite (s.sp-144+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable save0.frame (cell .linux p 1) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 1) (by decide)))
  have save2 : Spills .linux p s t1.mem 2 := Spills.push g save1 (by decide) a1
    (show reg s 30 = original s 1 from rfl)
  have align2 : t2.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a2 : t2.sp+16 = cell .linux p 2 := by
    change s.sp-144+16 = p.sp-144+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w2 : t2.mem.canWrite (t2.sp+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable save2.frame (cell .linux p 2) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 2) (by decide)))
  have save3 := Spills.push g save2 (by decide) a2
    (show reg t2 19 = original s 2 from rfl)
  have a3 : t2.sp+16+8 = cell .linux p 3 := by
    change s.sp-144+16+8 = p.sp-144+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w3 : t2.mem.canWrite (t2.sp+16+8) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable save2.frame (cell .linux p 3) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 3) (by decide)))
  have save4 : Spills .linux p s t3.mem 4 := Spills.push g save3 (by decide) a3
    (show reg t2 20 = original s 3 from rfl)
  have align3 : t3.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a4 : t3.sp+32 = cell .linux p 4 := by
    change s.sp-144+32 = p.sp-144+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w4 : t3.mem.canWrite (t3.sp+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable save4.frame (cell .linux p 4) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 4) (by decide)))
  have save5 := Spills.push g save4 (by decide) a4
    (show reg t3 21 = original s 4 from rfl)
  have a5 : t3.sp+32+8 = cell .linux p 5 := by
    change s.sp-144+32+8 = p.sp-144+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w5 : t3.mem.canWrite (t3.sp+32+8) 8 = true := by
    rw [a5]
    exact (MemoryFrame.writeable save4.frame (cell .linux p 5) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 5) (by decide)))
  have save6 : Spills .linux p s t4.mem 6 := Spills.push g save5 (by decide) a5
    (show reg t3 22 = original s 5 from rfl)
  have align4 : t4.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a6 : t4.sp+48 = cell .linux p 6 := by
    change s.sp-144+48 = p.sp-144+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w6 : t4.mem.canWrite (t4.sp+48) 8 = true := by
    rw [a6]
    exact (MemoryFrame.writeable save6.frame (cell .linux p 6) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 6) (by decide)))
  have save7 := Spills.push g save6 (by decide) a6
    (show reg t4 23 = original s 6 from rfl)
  have a7 : t4.sp+48+8 = cell .linux p 7 := by
    change s.sp-144+48+8 = p.sp-144+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w7 : t4.mem.canWrite (t4.sp+48+8) 8 = true := by
    rw [a7]
    exact (MemoryFrame.writeable save6.frame (cell .linux p 7) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 7) (by decide)))
  have save8 : Spills .linux p s t5.mem 8 := Spills.push g save7 (by decide) a7
    (show reg t4 24 = original s 7 from rfl)
  have align5 : t5.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a8 : t5.sp+64 = cell .linux p 8 := by
    change s.sp-144+64 = p.sp-144+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w8 : t5.mem.canWrite (t5.sp+64) 8 = true := by
    rw [a8]
    exact (MemoryFrame.writeable save8.frame (cell .linux p 8) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 8) (by decide)))
  have save9 := Spills.push g save8 (by decide) a8
    (show reg t5 25 = original s 8 from rfl)
  have a9 : t5.sp+64+8 = cell .linux p 9 := by
    change s.sp-144+64+8 = p.sp-144+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w9 : t5.mem.canWrite (t5.sp+64+8) 8 = true := by
    rw [a9]
    exact (MemoryFrame.writeable save8.frame (cell .linux p 9) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 9) (by decide)))
  have save10 : Spills .linux p s t6.mem 10 := Spills.push g save9 (by decide) a9
    (show reg t5 26 = original s 9 from rfl)
  have align6 : t6.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a10 : t6.sp+80 = cell .linux p 10 := by
    change s.sp-144+80 = p.sp-144+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w10 : t6.mem.canWrite (t6.sp+80) 8 = true := by
    rw [a10]
    exact (MemoryFrame.writeable save10.frame (cell .linux p 10) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 10) (by decide)))
  have save11 := Spills.push g save10 (by decide) a10
    (show reg t6 27 = original s 10 from rfl)
  have a11 : t6.sp+80+8 = cell .linux p 11 := by
    change s.sp-144+80+8 = p.sp-144+88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w11 : t6.mem.canWrite (t6.sp+80+8) 8 = true := by
    rw [a11]
    exact (MemoryFrame.writeable save10.frame (cell .linux p 11) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 11) (by decide)))
  have save12 : Spills .linux p s t7.mem 12 := Spills.push g save11 (by decide) a11
    (show reg t6 28 = original s 11 from rfl)
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) = ⟨plus p.entry 0,4,Operand.data .receive .linuxArm p (.frame .write 0 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show s.sp = p.sp from e.sp,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 8,4,Operand.data .receive .linuxArm p (.frame .write 16 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev3 : observe t3 (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 12,4,Operand.data .receive .linuxArm p (.frame .write 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev4 : observe t4 (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 16,4,Operand.data .receive .linuxArm p (.frame .write 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev5 : observe t5 (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 20,4,Operand.data .receive .linuxArm p (.frame .write 64 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,show t5.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev6 : observe t6 (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 24,4,Operand.data .receive .linuxArm p (.frame .write 80 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,show t6.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev7 : observe t7 (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 28,4,Operand.data .receive .linuxArm p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  refine ⟨t8,?_,⟨MemoryFrame.weaken save12.frame (fun _ h => .inl h),
    save12.saved,e.live,?_,rfl,fun _ _ _ => rfl,rfl⟩,?_,e.arg,e.list,save12.frame⟩
  rotate_left
  · change s.sp-144 = p.sp-144
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · change t7.pc+4 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ h => .inl h)) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) (by rfl) pc0 e.live (by intro h;cases h) ?_) ev0
  rw [opa9b77bfd_eq _ s align0 w0 w1,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live (by intro h;cases h) ?_) ev1
  rw [op910003fd_eq _ t1,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) ⟨2,by decide⟩
    (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc2 e.live (by intro h;cases h) ?_) ev2
  rw [opa90153f3_eq _ t2 align2 w2 w3,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save4.frame (fun _ h => .inl h)) ⟨3,by decide⟩
    (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 e.live (by intro h;cases h) ?_) ev3
  rw [opa9025bf5_eq _ t3 align3 w4 w5,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) ⟨4,by decide⟩
    (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 e.live (by intro h;cases h) ?_) ev4
  rw [opa90363f7_eq _ t4 align4 w6 w7,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save8.frame (fun _ h => .inl h)) ⟨5,by decide⟩
    (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc5 e.live (by intro h;cases h) ?_) ev5
  rw [opa9046bf9_eq _ t5 align5 w8 w9,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save10.frame (fun _ h => .inl h)) ⟨6,by decide⟩
    (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc6 e.live (by intro h;cases h) ?_) ev6
  rw [opa90573fb_eq _ t6 align6 w10 w11,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save12.frame (fun _ h => .inl h)) ⟨7,by decide⟩
    (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) (by rfl) pc7 e.live (by intro h;cases h) ?_) ev7
  rw [opaa0003f3_eq _ t7,step7]
  exact .nil _

theorem setup_macos {l : Load .macosArm} (e : Loaded .receive .macos l p s) :
    ∃ t, Segment (engine .macos p env) p.ret s ((Receive.beginPlan p .macosArm).take 8) t ∧
      Stable .macos p s t ∧ t.pc = plus p.entry 32 ∧
      reg t 19 = p.arg ∧ reg t 1 = p.list ∧ Before .macos p s.mem t.mem := by
  have g := e.geometry
  have save0 := Spills.start .macos p s
  let t1 : State := {s with
      sp := s.sp-144,
      mem := (s.mem.write64 (s.sp-144) (reg s 29)).write64 (s.sp-144+8) (reg s 30),
      pc := s.pc+4}
  have step0 : opa9b77bfd s = t1 := rfl
  have pc0 : s.pc = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := t1.mem,
      pc := t1.pc+4}
  have step1 : op910003fd t1 = t2 := rfl
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t2.mem.write64 (t2.sp+16) (reg t2 19)).write64 (t2.sp+16+8) (reg t2 20),
      pc := t2.pc+4}
  have step2 : opa90153f3 t2 = t3 := rfl
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t3.mem.write64 (t3.sp+32) (reg t3 21)).write64 (t3.sp+32+8) (reg t3 22),
      pc := t3.pc+4}
  have step3 : opa9025bf5 t3 = t4 := rfl
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t4.mem.write64 (t4.sp+48) (reg t4 23)).write64 (t4.sp+48+8) (reg t4 24),
      pc := t4.pc+4}
  have step4 : opa90363f7 t4 = t5 := rfl
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t5.mem.write64 (t5.sp+64) (reg t5 25)).write64 (t5.sp+64+8) (reg t5 26),
      pc := t5.pc+4}
  have step5 : opa9046bf9 t5 = t6 := rfl
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t6.mem.write64 (t6.sp+80) (reg t6 27)).write64 (t6.sp+80+8) (reg t6 28),
      pc := t6.pc+4}
  have step6 : opa90573fb t6 = t7 := rfl
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : State := {s with
      sp := s.sp-144,
      regs := t7.regs.write 19 (reg t7 0),
      mem := t7.mem,
      pc := t7.pc+4}
  have step7 : opaa0003f3 t7 = t8 := rfl
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have align0 : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [e.sp];simpa [profile,Quic.ShellAddress.ARM64.profile,Profile.stack] using g.align)
  have a0 : s.sp-144 = cell .macos p 0 := by
    change s.sp-144 = p.sp-144+0
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w0 : s.mem.canWrite (s.sp-144) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable save0.frame (cell .macos p 0) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 0) (by decide)))
  have save1 := Spills.push g save0 (by decide) a0
    (show reg s 29 = original s 0 from rfl)
  have a1 : s.sp-144+8 = cell .macos p 1 := by
    change s.sp-144+8 = p.sp-144+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w1 : s.mem.canWrite (s.sp-144+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable save0.frame (cell .macos p 1) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 1) (by decide)))
  have save2 : Spills .macos p s t1.mem 2 := Spills.push g save1 (by decide) a1
    (show reg s 30 = original s 1 from rfl)
  have align2 : t2.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a2 : t2.sp+16 = cell .macos p 2 := by
    change s.sp-144+16 = p.sp-144+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w2 : t2.mem.canWrite (t2.sp+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable save2.frame (cell .macos p 2) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 2) (by decide)))
  have save3 := Spills.push g save2 (by decide) a2
    (show reg t2 19 = original s 2 from rfl)
  have a3 : t2.sp+16+8 = cell .macos p 3 := by
    change s.sp-144+16+8 = p.sp-144+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w3 : t2.mem.canWrite (t2.sp+16+8) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable save2.frame (cell .macos p 3) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 3) (by decide)))
  have save4 : Spills .macos p s t3.mem 4 := Spills.push g save3 (by decide) a3
    (show reg t2 20 = original s 3 from rfl)
  have align3 : t3.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a4 : t3.sp+32 = cell .macos p 4 := by
    change s.sp-144+32 = p.sp-144+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w4 : t3.mem.canWrite (t3.sp+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable save4.frame (cell .macos p 4) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 4) (by decide)))
  have save5 := Spills.push g save4 (by decide) a4
    (show reg t3 21 = original s 4 from rfl)
  have a5 : t3.sp+32+8 = cell .macos p 5 := by
    change s.sp-144+32+8 = p.sp-144+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w5 : t3.mem.canWrite (t3.sp+32+8) 8 = true := by
    rw [a5]
    exact (MemoryFrame.writeable save4.frame (cell .macos p 5) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 5) (by decide)))
  have save6 : Spills .macos p s t4.mem 6 := Spills.push g save5 (by decide) a5
    (show reg t3 22 = original s 5 from rfl)
  have align4 : t4.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a6 : t4.sp+48 = cell .macos p 6 := by
    change s.sp-144+48 = p.sp-144+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w6 : t4.mem.canWrite (t4.sp+48) 8 = true := by
    rw [a6]
    exact (MemoryFrame.writeable save6.frame (cell .macos p 6) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 6) (by decide)))
  have save7 := Spills.push g save6 (by decide) a6
    (show reg t4 23 = original s 6 from rfl)
  have a7 : t4.sp+48+8 = cell .macos p 7 := by
    change s.sp-144+48+8 = p.sp-144+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w7 : t4.mem.canWrite (t4.sp+48+8) 8 = true := by
    rw [a7]
    exact (MemoryFrame.writeable save6.frame (cell .macos p 7) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 7) (by decide)))
  have save8 : Spills .macos p s t5.mem 8 := Spills.push g save7 (by decide) a7
    (show reg t4 24 = original s 7 from rfl)
  have align5 : t5.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a8 : t5.sp+64 = cell .macos p 8 := by
    change s.sp-144+64 = p.sp-144+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w8 : t5.mem.canWrite (t5.sp+64) 8 = true := by
    rw [a8]
    exact (MemoryFrame.writeable save8.frame (cell .macos p 8) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 8) (by decide)))
  have save9 := Spills.push g save8 (by decide) a8
    (show reg t5 25 = original s 8 from rfl)
  have a9 : t5.sp+64+8 = cell .macos p 9 := by
    change s.sp-144+64+8 = p.sp-144+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w9 : t5.mem.canWrite (t5.sp+64+8) 8 = true := by
    rw [a9]
    exact (MemoryFrame.writeable save8.frame (cell .macos p 9) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 9) (by decide)))
  have save10 : Spills .macos p s t6.mem 10 := Spills.push g save9 (by decide) a9
    (show reg t5 26 = original s 9 from rfl)
  have align6 : t6.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a10 : t6.sp+80 = cell .macos p 10 := by
    change s.sp-144+80 = p.sp-144+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w10 : t6.mem.canWrite (t6.sp+80) 8 = true := by
    rw [a10]
    exact (MemoryFrame.writeable save10.frame (cell .macos p 10) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 10) (by decide)))
  have save11 := Spills.push g save10 (by decide) a10
    (show reg t6 27 = original s 10 from rfl)
  have a11 : t6.sp+80+8 = cell .macos p 11 := by
    change s.sp-144+80+8 = p.sp-144+88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w11 : t6.mem.canWrite (t6.sp+80+8) 8 = true := by
    rw [a11]
    exact (MemoryFrame.writeable save10.frame (cell .macos p 11) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 11) (by decide)))
  have save12 : Spills .macos p s t7.mem 12 := Spills.push g save11 (by decide) a11
    (show reg t6 28 = original s 11 from rfl)
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) = ⟨plus p.entry 0,4,Operand.data .receive .macosArm p (.frame .write 0 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show s.sp = p.sp from e.sp,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 8,4,Operand.data .receive .macosArm p (.frame .write 16 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev3 : observe t3 (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 12,4,Operand.data .receive .macosArm p (.frame .write 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev4 : observe t4 (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 16,4,Operand.data .receive .macosArm p (.frame .write 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev5 : observe t5 (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 20,4,Operand.data .receive .macosArm p (.frame .write 64 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,show t5.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev6 : observe t6 (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 24,4,Operand.data .receive .macosArm p (.frame .write 80 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,show t6.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev7 : observe t7 (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 28,4,Operand.data .receive .macosArm p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  refine ⟨t8,?_,⟨MemoryFrame.weaken save12.frame (fun _ h => .inl h),
    save12.saved,e.live,?_,rfl,fun _ _ _ => rfl,rfl⟩,?_,e.arg,e.list,save12.frame⟩
  rotate_left
  · change s.sp-144 = p.sp-144
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · change t7.pc+4 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ h => .inl h)) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) (by rfl) pc0 e.live (by intro h;cases h) ?_) ev0
  rw [opa9b77bfd_eq _ s align0 w0 w1,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live (by intro h;cases h) ?_) ev1
  rw [op910003fd_eq _ t1,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) ⟨2,by decide⟩
    (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc2 e.live (by intro h;cases h) ?_) ev2
  rw [opa90153f3_eq _ t2 align2 w2 w3,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save4.frame (fun _ h => .inl h)) ⟨3,by decide⟩
    (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 e.live (by intro h;cases h) ?_) ev3
  rw [opa9025bf5_eq _ t3 align3 w4 w5,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) ⟨4,by decide⟩
    (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 e.live (by intro h;cases h) ?_) ev4
  rw [opa90363f7_eq _ t4 align4 w6 w7,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save8.frame (fun _ h => .inl h)) ⟨5,by decide⟩
    (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc5 e.live (by intro h;cases h) ?_) ev5
  rw [opa9046bf9_eq _ t5 align5 w8 w9,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save10.frame (fun _ h => .inl h)) ⟨6,by decide⟩
    (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc6 e.live (by intro h;cases h) ?_) ev6
  rw [opa90573fb_eq _ t6 align6 w10 w11,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save12.frame (fun _ h => .inl h)) ⟨7,by decide⟩
    (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) (by rfl) pc7 e.live (by intro h;cases h) ?_) ev7
  rw [opaa0003f3_eq _ t7,step7]
  exact .nil _

theorem setup_windows {l : Load .windowsArm} (e : Loaded .receive .windows l p s) :
    ∃ t, Segment (engine .windows p env) p.ret s ((Receive.beginPlan p .windowsArm).take 8) t ∧
      Stable .windows p s t ∧ t.pc = plus p.entry 32 ∧
      reg t 19 = p.arg ∧ reg t 1 = p.list ∧ Before .windows p s.mem t.mem := by
  have g := e.geometry
  have save0 := Spills.start .windows p s
  let t1 : State := {s with
      sp := s.sp-144,
      mem := (s.mem.write64 (s.sp-144) (reg s 29)).write64 (s.sp-144+8) (reg s 30),
      pc := s.pc+4}
  have step0 : opa9b77bfd s = t1 := rfl
  have pc0 : s.pc = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := t1.mem,
      pc := t1.pc+4}
  have step1 : op910003fd t1 = t2 := rfl
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t2.mem.write64 (t2.sp+16) (reg t2 19)).write64 (t2.sp+16+8) (reg t2 20),
      pc := t2.pc+4}
  have step2 : opa90153f3 t2 = t3 := rfl
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t3.mem.write64 (t3.sp+32) (reg t3 21)).write64 (t3.sp+32+8) (reg t3 22),
      pc := t3.pc+4}
  have step3 : opa9025bf5 t3 = t4 := rfl
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t4.mem.write64 (t4.sp+48) (reg t4 23)).write64 (t4.sp+48+8) (reg t4 24),
      pc := t4.pc+4}
  have step4 : opa90363f7 t4 = t5 := rfl
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t5.mem.write64 (t5.sp+64) (reg t5 25)).write64 (t5.sp+64+8) (reg t5 26),
      pc := t5.pc+4}
  have step5 : opa9046bf9 t5 = t6 := rfl
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : State := {s with
      sp := s.sp-144,
      regs := s.regs.write 29 (s.sp-144),
      mem := (t6.mem.write64 (t6.sp+80) (reg t6 27)).write64 (t6.sp+80+8) (reg t6 28),
      pc := t6.pc+4}
  have step6 : opa90573fb t6 = t7 := rfl
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : State := {s with
      sp := s.sp-144,
      regs := t7.regs.write 19 (reg t7 0),
      mem := t7.mem,
      pc := t7.pc+4}
  have step7 : opaa0003f3 t7 = t8 := rfl
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have align0 : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [e.sp];simpa [profile,Quic.ShellAddress.ARM64.profile,Profile.stack] using g.align)
  have a0 : s.sp-144 = cell .windows p 0 := by
    change s.sp-144 = p.sp-144+0
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w0 : s.mem.canWrite (s.sp-144) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable save0.frame (cell .windows p 0) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 0) (by decide)))
  have save1 := Spills.push g save0 (by decide) a0
    (show reg s 29 = original s 0 from rfl)
  have a1 : s.sp-144+8 = cell .windows p 1 := by
    change s.sp-144+8 = p.sp-144+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w1 : s.mem.canWrite (s.sp-144+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable save0.frame (cell .windows p 1) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 1) (by decide)))
  have save2 : Spills .windows p s t1.mem 2 := Spills.push g save1 (by decide) a1
    (show reg s 30 = original s 1 from rfl)
  have align2 : t2.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a2 : t2.sp+16 = cell .windows p 2 := by
    change s.sp-144+16 = p.sp-144+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w2 : t2.mem.canWrite (t2.sp+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable save2.frame (cell .windows p 2) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 2) (by decide)))
  have save3 := Spills.push g save2 (by decide) a2
    (show reg t2 19 = original s 2 from rfl)
  have a3 : t2.sp+16+8 = cell .windows p 3 := by
    change s.sp-144+16+8 = p.sp-144+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w3 : t2.mem.canWrite (t2.sp+16+8) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable save2.frame (cell .windows p 3) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 3) (by decide)))
  have save4 : Spills .windows p s t3.mem 4 := Spills.push g save3 (by decide) a3
    (show reg t2 20 = original s 3 from rfl)
  have align3 : t3.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a4 : t3.sp+32 = cell .windows p 4 := by
    change s.sp-144+32 = p.sp-144+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w4 : t3.mem.canWrite (t3.sp+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable save4.frame (cell .windows p 4) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 4) (by decide)))
  have save5 := Spills.push g save4 (by decide) a4
    (show reg t3 21 = original s 4 from rfl)
  have a5 : t3.sp+32+8 = cell .windows p 5 := by
    change s.sp-144+32+8 = p.sp-144+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w5 : t3.mem.canWrite (t3.sp+32+8) 8 = true := by
    rw [a5]
    exact (MemoryFrame.writeable save4.frame (cell .windows p 5) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 5) (by decide)))
  have save6 : Spills .windows p s t4.mem 6 := Spills.push g save5 (by decide) a5
    (show reg t3 22 = original s 5 from rfl)
  have align4 : t4.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a6 : t4.sp+48 = cell .windows p 6 := by
    change s.sp-144+48 = p.sp-144+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w6 : t4.mem.canWrite (t4.sp+48) 8 = true := by
    rw [a6]
    exact (MemoryFrame.writeable save6.frame (cell .windows p 6) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 6) (by decide)))
  have save7 := Spills.push g save6 (by decide) a6
    (show reg t4 23 = original s 6 from rfl)
  have a7 : t4.sp+48+8 = cell .windows p 7 := by
    change s.sp-144+48+8 = p.sp-144+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w7 : t4.mem.canWrite (t4.sp+48+8) 8 = true := by
    rw [a7]
    exact (MemoryFrame.writeable save6.frame (cell .windows p 7) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 7) (by decide)))
  have save8 : Spills .windows p s t5.mem 8 := Spills.push g save7 (by decide) a7
    (show reg t4 24 = original s 7 from rfl)
  have align5 : t5.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a8 : t5.sp+64 = cell .windows p 8 := by
    change s.sp-144+64 = p.sp-144+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w8 : t5.mem.canWrite (t5.sp+64) 8 = true := by
    rw [a8]
    exact (MemoryFrame.writeable save8.frame (cell .windows p 8) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 8) (by decide)))
  have save9 := Spills.push g save8 (by decide) a8
    (show reg t5 25 = original s 8 from rfl)
  have a9 : t5.sp+64+8 = cell .windows p 9 := by
    change s.sp-144+64+8 = p.sp-144+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w9 : t5.mem.canWrite (t5.sp+64+8) 8 = true := by
    rw [a9]
    exact (MemoryFrame.writeable save8.frame (cell .windows p 9) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 9) (by decide)))
  have save10 : Spills .windows p s t6.mem 10 := Spills.push g save9 (by decide) a9
    (show reg t5 26 = original s 9 from rfl)
  have align6 : t6.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-144).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] using alignedFrame g)
  have a10 : t6.sp+80 = cell .windows p 10 := by
    change s.sp-144+80 = p.sp-144+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w10 : t6.mem.canWrite (t6.sp+80) 8 = true := by
    rw [a10]
    exact (MemoryFrame.writeable save10.frame (cell .windows p 10) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 10) (by decide)))
  have save11 := Spills.push g save10 (by decide) a10
    (show reg t6 27 = original s 10 from rfl)
  have a11 : t6.sp+80+8 = cell .windows p 11 := by
    change s.sp-144+80+8 = p.sp-144+88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w11 : t6.mem.canWrite (t6.sp+80+8) 8 = true := by
    rw [a11]
    exact (MemoryFrame.writeable save10.frame (cell .windows p 11) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 11) (by decide)))
  have save12 : Spills .windows p s t7.mem 12 := Spills.push g save11 (by decide) a11
    (show reg t6 28 = original s 11 from rfl)
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) = ⟨plus p.entry 0,4,Operand.data .receive .windowsArm p (.frame .write 0 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show s.sp = p.sp from e.sp,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 8,4,Operand.data .receive .windowsArm p (.frame .write 16 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev3 : observe t3 (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 12,4,Operand.data .receive .windowsArm p (.frame .write 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev4 : observe t4 (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 16,4,Operand.data .receive .windowsArm p (.frame .write 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev5 : observe t5 (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 20,4,Operand.data .receive .windowsArm p (.frame .write 64 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,show t5.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev6 : observe t6 (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 24,4,Operand.data .receive .windowsArm p (.frame .write 80 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,show t6.sp = p.sp-144 from (congrArg (fun x : Word => x-144) e.sp),Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg]
  have ev7 : observe t7 (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 28,4,Operand.data .receive .windowsArm p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  refine ⟨t8,?_,⟨MemoryFrame.weaken save12.frame (fun _ h => .inl h),
    save12.saved,e.live,?_,rfl,fun _ _ _ => rfl,rfl⟩,?_,e.arg,e.list,save12.frame⟩
  rotate_left
  · change s.sp-144 = p.sp-144
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · change t7.pc+4 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ h => .inl h)) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))) (by rfl) pc0 e.live (by intro h;cases h) ?_) ev0
  rw [opa9b77bfd_eq _ s align0 w0 w1,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live (by intro h;cases h) ?_) ev1
  rw [op910003fd_eq _ t1,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) ⟨2,by decide⟩
    (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc2 e.live (by intro h;cases h) ?_) ev2
  rw [opa90153f3_eq _ t2 align2 w2 w3,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save4.frame (fun _ h => .inl h)) ⟨3,by decide⟩
    (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 e.live (by intro h;cases h) ?_) ev3
  rw [opa9025bf5_eq _ t3 align3 w4 w5,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) ⟨4,by decide⟩
    (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 e.live (by intro h;cases h) ?_) ev4
  rw [opa90363f7_eq _ t4 align4 w6 w7,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save8.frame (fun _ h => .inl h)) ⟨5,by decide⟩
    (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc5 e.live (by intro h;cases h) ?_) ev5
  rw [opa9046bf9_eq _ t5 align5 w8 w9,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save10.frame (fun _ h => .inl h)) ⟨6,by decide⟩
    (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc6 e.live (by intro h;cases h) ?_) ev6
  rw [opa90573fb_eq _ t6 align6 w10 w11,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save12.frame (fun _ h => .inl h)) ⟨7,by decide⟩
    (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) (by rfl) pc7 e.live (by intro h;cases h) ?_) ev7
  rw [opaa0003f3_eq _ t7,step7]
  exact .nil _

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
