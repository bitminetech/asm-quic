import Proofs.QuicShellCloseARM64Saved

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 750000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem regPC (t : State) (v : Word) (j : BitVec 5) :
    reg {t with pc := v} j = reg t j := rfl

def Started (os : OS) (p : Key) (s : State) (n : Nat) := ∃ t,
    Segment (engine os p) p.ret s (headPlan p (profile os)) t ∧
    LoopState os p s n 0 n t ∧ (model os).Keeps p 0 s t

theorem setup_linux {l : Load .linuxArm} (e : Loaded .linux l p s) (bound : n ≤ 4)
    (count : s.mem.read64 (p.ctx+8) = BitVec.ofNat 64 n) : Started .linux p s n := by
  have g := e.geometry
  have save0 := Spills.start .linux p s
  let t1 : State := {s with
      sp := s.sp-96,
      mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30),
      pc := s.pc+4}
  have step0 : opa9ba7bfd s = t1 := rfl
  have pc0 : s.pc = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := t1.mem,
      pc := t1.pc+4}
  have step1 : op910003fd t1 = t2 := rfl
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t2.mem.write64 (t2.sp+16) (reg t2 19)).write64 (t2.sp+16+8) (reg t2 20),
      pc := t2.pc+4}
  have step2 : opa90153f3 t2 = t3 := rfl
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t3.mem.write64 (t3.sp+32) (reg t3 21)).write64 (t3.sp+32+8) (reg t3 22),
      pc := t3.pc+4}
  have step3 : opa9025bf5 t3 = t4 := rfl
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t4.mem.write64 (t4.sp+48) (reg t4 23)).write64 (t4.sp+48+8) (reg t4 24),
      pc := t4.pc+4}
  have step4 : opa90363f7 t4 = t5 := rfl
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t5.mem.write64 (t5.sp+64) (reg t5 25)).write64 (t5.sp+64+8) (reg t5 26),
      pc := t5.pc+4}
  have step5 : opa9046bf9 t5 = t6 := rfl
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t6.mem.write64 (t6.sp+80) (reg t6 27)).write64 (t6.sp+80+8) (reg t6 28),
      pc := t6.pc+4}
  have step6 : opa90573fb t6 = t7 := rfl
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : State := {s with
      sp := s.sp-96,
      regs := t7.regs.write 19 (reg t7 0),
      mem := t7.mem,
      pc := t7.pc+4}
  have step7 : opaa0003f3 t7 = t8 := rfl
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 : State := {s with
      sp := s.sp-96,
      regs := t8.regs.write 20 (t8.mem.read64 (reg t8 19+8)),
      mem := t7.mem,
      pc := t8.pc+4}
  have step8 : opf9400674 t8 = t9 := rfl
  have pc8 : t8.pc = plus p.entry 32 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 : State := {s with
      sp := s.sp-96,
      regs := t9.regs.write 21 (reg t9 19+16),
      mem := t7.mem,
      pc := t9.pc+4}
  have step9 : op91004275 t9 = t10 := rfl
  have pc9 : t9.pc = plus p.entry 36 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := opb4000114 t10
  have pc10 : t10.pc = plus p.entry 40 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have align0 : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [e.sp];simpa [profile,Profile.stack] using g.align)
  have a0 : s.sp-96 = cell .linux p 0 := by
    change s.sp-96 = p.sp-96+0
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w0 : s.mem.canWrite (s.sp-96) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable save0.frame (cell .linux p 0) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 0) (by decide)))
  have save1 := Spills.push g save0 (by decide) a0
    (show reg s 29 = original s 0 from rfl)
  have a1 : s.sp-96+8 = cell .linux p 1 := by
    change s.sp-96+8 = p.sp-96+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w1 : s.mem.canWrite (s.sp-96+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable save0.frame (cell .linux p 1) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 1) (by decide)))
  have save2 : Spills .linux p s t1.mem 2 := Spills.push g save1 (by decide) a1
    (show reg s 30 = original s 1 from rfl)
  have align2 : t2.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a2 : t2.sp+16 = cell .linux p 2 := by
    change s.sp-96+16 = p.sp-96+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w2 : t2.mem.canWrite (t2.sp+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable save2.frame (cell .linux p 2) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 2) (by decide)))
  have save3 := Spills.push g save2 (by decide) a2
    (show reg t2 19 = original s 2 from rfl)
  have a3 : t2.sp+16+8 = cell .linux p 3 := by
    change s.sp-96+16+8 = p.sp-96+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w3 : t2.mem.canWrite (t2.sp+16+8) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable save2.frame (cell .linux p 3) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 3) (by decide)))
  have save4 : Spills .linux p s t3.mem 4 := Spills.push g save3 (by decide) a3
    (show reg t2 20 = original s 3 from rfl)
  have align3 : t3.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a4 : t3.sp+32 = cell .linux p 4 := by
    change s.sp-96+32 = p.sp-96+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w4 : t3.mem.canWrite (t3.sp+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable save4.frame (cell .linux p 4) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 4) (by decide)))
  have save5 := Spills.push g save4 (by decide) a4
    (show reg t3 21 = original s 4 from rfl)
  have a5 : t3.sp+32+8 = cell .linux p 5 := by
    change s.sp-96+32+8 = p.sp-96+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w5 : t3.mem.canWrite (t3.sp+32+8) 8 = true := by
    rw [a5]
    exact (MemoryFrame.writeable save4.frame (cell .linux p 5) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 5) (by decide)))
  have save6 : Spills .linux p s t4.mem 6 := Spills.push g save5 (by decide) a5
    (show reg t3 22 = original s 5 from rfl)
  have align4 : t4.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a6 : t4.sp+48 = cell .linux p 6 := by
    change s.sp-96+48 = p.sp-96+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w6 : t4.mem.canWrite (t4.sp+48) 8 = true := by
    rw [a6]
    exact (MemoryFrame.writeable save6.frame (cell .linux p 6) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 6) (by decide)))
  have save7 := Spills.push g save6 (by decide) a6
    (show reg t4 23 = original s 6 from rfl)
  have a7 : t4.sp+48+8 = cell .linux p 7 := by
    change s.sp-96+48+8 = p.sp-96+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w7 : t4.mem.canWrite (t4.sp+48+8) 8 = true := by
    rw [a7]
    exact (MemoryFrame.writeable save6.frame (cell .linux p 7) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 7) (by decide)))
  have save8 : Spills .linux p s t5.mem 8 := Spills.push g save7 (by decide) a7
    (show reg t4 24 = original s 7 from rfl)
  have align5 : t5.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a8 : t5.sp+64 = cell .linux p 8 := by
    change s.sp-96+64 = p.sp-96+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w8 : t5.mem.canWrite (t5.sp+64) 8 = true := by
    rw [a8]
    exact (MemoryFrame.writeable save8.frame (cell .linux p 8) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 8) (by decide)))
  have save9 := Spills.push g save8 (by decide) a8
    (show reg t5 25 = original s 8 from rfl)
  have a9 : t5.sp+64+8 = cell .linux p 9 := by
    change s.sp-96+64+8 = p.sp-96+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w9 : t5.mem.canWrite (t5.sp+64+8) 8 = true := by
    rw [a9]
    exact (MemoryFrame.writeable save8.frame (cell .linux p 9) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 9) (by decide)))
  have save10 : Spills .linux p s t6.mem 10 := Spills.push g save9 (by decide) a9
    (show reg t5 26 = original s 9 from rfl)
  have align6 : t6.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a10 : t6.sp+80 = cell .linux p 10 := by
    change s.sp-96+80 = p.sp-96+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w10 : t6.mem.canWrite (t6.sp+80) 8 = true := by
    rw [a10]
    exact (MemoryFrame.writeable save10.frame (cell .linux p 10) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 10) (by decide)))
  have save11 := Spills.push g save10 (by decide) a10
    (show reg t6 27 = original s 10 from rfl)
  have a11 : t6.sp+80+8 = cell .linux p 11 := by
    change s.sp-96+80+8 = p.sp-96+88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w11 : t6.mem.canWrite (t6.sp+80+8) 8 = true := by
    rw [a11]
    exact (MemoryFrame.writeable save10.frame (cell .linux p 11) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 11) (by decide)))
  have save12 : Spills .linux p s t7.mem 12 := Spills.push g save11 (by decide) a11
    (show reg t6 28 = original s 11 from rfl)
  have ctx8 : reg t8 19 = p.ctx := e.ctx
  have load8 : t8.mem.canRead (reg t8 19+8) 8 = true := by
    rw [ctx8]
    exact save12.frame.readable _ _ (e.contextRead _ _ (contextCount g))
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) = ⟨plus p.entry 0,4,Operand.data .linuxArm p 0 (.frame .write 0 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show s.sp = p.sp from e.sp,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,Operand.data .linuxArm p 0 .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 8,4,Operand.data .linuxArm p 0 (.frame .write 16 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev3 : observe t3 (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 12,4,Operand.data .linuxArm p 0 (.frame .write 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev4 : observe t4 (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 16,4,Operand.data .linuxArm p 0 (.frame .write 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev5 : observe t5 (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 20,4,Operand.data .linuxArm p 0 (.frame .write 64 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,show t5.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev6 : observe t6 (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 24,4,Operand.data .linuxArm p 0 (.frame .write 80 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,show t6.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev7 : observe t7 (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 28,4,Operand.data .linuxArm p 0 .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 32,4,Operand.data .linuxArm p 0 (.count .read 8)⟩ := by
    simp [observe,pc8,Operand.data,State.readReg64,MemWidth.bytes] <;> exact ctx8
  have ev9 : observe t9 (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) = ⟨plus p.entry 36,4,Operand.data .linuxArm p 0 .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have ev10 : observe t10 (.cbz .W64 false (.gpr 20) 32) = ⟨plus p.entry 40,4,Operand.data .linuxArm p 0 .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have cnt : t8.mem.read64 (p.ctx+8) = BitVec.ofNat 64 n :=
    (countSame g save12.frame).trans count
  have left : reg t10 20 = BitVec.ofNat 64 n := by
    change t8.mem.read64 (reg t8 19+8) = _
    rw [ctx8,cnt]
  have test : (reg t10 20 == 0#64) = decide (n = 0) := by
    rw [left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have branch : opb4000114 t10 = {t10 with pc := dest .linux p n} := by
    unfold opb4000114
    rw [test]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,pc10,plus,BitVec.add_assoc]
  refine ⟨t11,?_,?_⟩
  rotate_left
  ·
    unfold t11
    rw [branch]
    refine ⟨⟨⟨MemoryFrame.weaken save12.frame (fun _ h => .inl (.inl h)),
      MemoryFrame.weaken save12.frame (fun _ => Or.inl),save12.saved,e.live,?_,
      rfl,fun _ _ _ => rfl,rfl⟩,rfl,e.ctx,?_,(regPC t10 _ 20).trans left⟩,
      wordsKeep g (by decide) (MemoryFrame.weaken save12.frame (fun _ => Or.inl))⟩
    · change s.sp-96 = p.sp-96
      rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    · change reg s 0+16 = p.ctx+16
      rw [e.ctx]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ => Or.inl)) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) (by rfl) pc0 e.live (by intro h;cases h) ?_) ev0
  rw [opa9ba7bfd_eq _ s align0 w0 w1,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live (by intro h;cases h) ?_) ev1
  rw [op910003fd_eq _ t1,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) ⟨2,by decide⟩
    (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc2 e.live (by intro h;cases h) ?_) ev2
  rw [opa90153f3_eq _ t2 align2 w2 w3,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save4.frame (fun _ => Or.inl)) ⟨3,by decide⟩
    (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 e.live (by intro h;cases h) ?_) ev3
  rw [opa9025bf5_eq _ t3 align3 w4 w5,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) ⟨4,by decide⟩
    (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 e.live (by intro h;cases h) ?_) ev4
  rw [opa90363f7_eq _ t4 align4 w6 w7,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save8.frame (fun _ => Or.inl)) ⟨5,by decide⟩
    (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc5 e.live (by intro h;cases h) ?_) ev5
  rw [opa9046bf9_eq _ t5 align5 w8 w9,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save10.frame (fun _ => Or.inl)) ⟨6,by decide⟩
    (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc6 e.live (by intro h;cases h) ?_) ev6
  rw [opa90573fb_eq _ t6 align6 w10 w11,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨7,by decide⟩
    (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) (by rfl) pc7 e.live (by intro h;cases h) ?_) ev7
  rw [opaa0003f3_eq _ t7,step7]
  refine congrStep (bodyStep (t := t8) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨8,by decide⟩
    (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) (by rfl) pc8 e.live (by intro h;cases h) ?_) ev8
  rw [opf9400674_eq _ t8 load8,step8]
  refine congrStep (bodyStep (t := t9) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨9,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) (by rfl) pc9 e.live (by intro h;cases h) ?_) ev9
  rw [op91004275_eq _ t9,step9]
  refine congrStep (bodyStep (t := t10) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨10,by decide⟩
    (.cbz .W64 false (.gpr 20) 32) (by rfl) pc10 e.live (by intro h;cases h) ?_) ev10
  rw [opb4000114_eq _ t10]
  exact .nil _

theorem setup_macos {l : Load .macosArm} (e : Loaded .macos l p s) (bound : n ≤ 4)
    (count : s.mem.read64 (p.ctx+8) = BitVec.ofNat 64 n) : Started .macos p s n := by
  have g := e.geometry
  have save0 := Spills.start .macos p s
  let t1 : State := {s with
      sp := s.sp-96,
      mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30),
      pc := s.pc+4}
  have step0 : opa9ba7bfd s = t1 := rfl
  have pc0 : s.pc = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := t1.mem,
      pc := t1.pc+4}
  have step1 : op910003fd t1 = t2 := rfl
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t2.mem.write64 (t2.sp+16) (reg t2 19)).write64 (t2.sp+16+8) (reg t2 20),
      pc := t2.pc+4}
  have step2 : opa90153f3 t2 = t3 := rfl
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t3.mem.write64 (t3.sp+32) (reg t3 21)).write64 (t3.sp+32+8) (reg t3 22),
      pc := t3.pc+4}
  have step3 : opa9025bf5 t3 = t4 := rfl
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t4.mem.write64 (t4.sp+48) (reg t4 23)).write64 (t4.sp+48+8) (reg t4 24),
      pc := t4.pc+4}
  have step4 : opa90363f7 t4 = t5 := rfl
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t5.mem.write64 (t5.sp+64) (reg t5 25)).write64 (t5.sp+64+8) (reg t5 26),
      pc := t5.pc+4}
  have step5 : opa9046bf9 t5 = t6 := rfl
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t6.mem.write64 (t6.sp+80) (reg t6 27)).write64 (t6.sp+80+8) (reg t6 28),
      pc := t6.pc+4}
  have step6 : opa90573fb t6 = t7 := rfl
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : State := {s with
      sp := s.sp-96,
      regs := t7.regs.write 19 (reg t7 0),
      mem := t7.mem,
      pc := t7.pc+4}
  have step7 : opaa0003f3 t7 = t8 := rfl
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 : State := {s with
      sp := s.sp-96,
      regs := t8.regs.write 20 (t8.mem.read64 (reg t8 19+8)),
      mem := t7.mem,
      pc := t8.pc+4}
  have step8 : opf9400674 t8 = t9 := rfl
  have pc8 : t8.pc = plus p.entry 32 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 : State := {s with
      sp := s.sp-96,
      regs := t9.regs.write 21 (reg t9 19+16),
      mem := t7.mem,
      pc := t9.pc+4}
  have step9 : op91004275 t9 = t10 := rfl
  have pc9 : t9.pc = plus p.entry 36 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := opb40000f4 t10
  have pc10 : t10.pc = plus p.entry 40 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have align0 : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [e.sp];simpa [profile,Profile.stack] using g.align)
  have a0 : s.sp-96 = cell .macos p 0 := by
    change s.sp-96 = p.sp-96+0
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w0 : s.mem.canWrite (s.sp-96) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable save0.frame (cell .macos p 0) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 0) (by decide)))
  have save1 := Spills.push g save0 (by decide) a0
    (show reg s 29 = original s 0 from rfl)
  have a1 : s.sp-96+8 = cell .macos p 1 := by
    change s.sp-96+8 = p.sp-96+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w1 : s.mem.canWrite (s.sp-96+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable save0.frame (cell .macos p 1) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 1) (by decide)))
  have save2 : Spills .macos p s t1.mem 2 := Spills.push g save1 (by decide) a1
    (show reg s 30 = original s 1 from rfl)
  have align2 : t2.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a2 : t2.sp+16 = cell .macos p 2 := by
    change s.sp-96+16 = p.sp-96+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w2 : t2.mem.canWrite (t2.sp+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable save2.frame (cell .macos p 2) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 2) (by decide)))
  have save3 := Spills.push g save2 (by decide) a2
    (show reg t2 19 = original s 2 from rfl)
  have a3 : t2.sp+16+8 = cell .macos p 3 := by
    change s.sp-96+16+8 = p.sp-96+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w3 : t2.mem.canWrite (t2.sp+16+8) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable save2.frame (cell .macos p 3) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 3) (by decide)))
  have save4 : Spills .macos p s t3.mem 4 := Spills.push g save3 (by decide) a3
    (show reg t2 20 = original s 3 from rfl)
  have align3 : t3.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a4 : t3.sp+32 = cell .macos p 4 := by
    change s.sp-96+32 = p.sp-96+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w4 : t3.mem.canWrite (t3.sp+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable save4.frame (cell .macos p 4) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 4) (by decide)))
  have save5 := Spills.push g save4 (by decide) a4
    (show reg t3 21 = original s 4 from rfl)
  have a5 : t3.sp+32+8 = cell .macos p 5 := by
    change s.sp-96+32+8 = p.sp-96+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w5 : t3.mem.canWrite (t3.sp+32+8) 8 = true := by
    rw [a5]
    exact (MemoryFrame.writeable save4.frame (cell .macos p 5) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 5) (by decide)))
  have save6 : Spills .macos p s t4.mem 6 := Spills.push g save5 (by decide) a5
    (show reg t3 22 = original s 5 from rfl)
  have align4 : t4.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a6 : t4.sp+48 = cell .macos p 6 := by
    change s.sp-96+48 = p.sp-96+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w6 : t4.mem.canWrite (t4.sp+48) 8 = true := by
    rw [a6]
    exact (MemoryFrame.writeable save6.frame (cell .macos p 6) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 6) (by decide)))
  have save7 := Spills.push g save6 (by decide) a6
    (show reg t4 23 = original s 6 from rfl)
  have a7 : t4.sp+48+8 = cell .macos p 7 := by
    change s.sp-96+48+8 = p.sp-96+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w7 : t4.mem.canWrite (t4.sp+48+8) 8 = true := by
    rw [a7]
    exact (MemoryFrame.writeable save6.frame (cell .macos p 7) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 7) (by decide)))
  have save8 : Spills .macos p s t5.mem 8 := Spills.push g save7 (by decide) a7
    (show reg t4 24 = original s 7 from rfl)
  have align5 : t5.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a8 : t5.sp+64 = cell .macos p 8 := by
    change s.sp-96+64 = p.sp-96+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w8 : t5.mem.canWrite (t5.sp+64) 8 = true := by
    rw [a8]
    exact (MemoryFrame.writeable save8.frame (cell .macos p 8) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 8) (by decide)))
  have save9 := Spills.push g save8 (by decide) a8
    (show reg t5 25 = original s 8 from rfl)
  have a9 : t5.sp+64+8 = cell .macos p 9 := by
    change s.sp-96+64+8 = p.sp-96+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w9 : t5.mem.canWrite (t5.sp+64+8) 8 = true := by
    rw [a9]
    exact (MemoryFrame.writeable save8.frame (cell .macos p 9) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 9) (by decide)))
  have save10 : Spills .macos p s t6.mem 10 := Spills.push g save9 (by decide) a9
    (show reg t5 26 = original s 9 from rfl)
  have align6 : t6.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a10 : t6.sp+80 = cell .macos p 10 := by
    change s.sp-96+80 = p.sp-96+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w10 : t6.mem.canWrite (t6.sp+80) 8 = true := by
    rw [a10]
    exact (MemoryFrame.writeable save10.frame (cell .macos p 10) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 10) (by decide)))
  have save11 := Spills.push g save10 (by decide) a10
    (show reg t6 27 = original s 10 from rfl)
  have a11 : t6.sp+80+8 = cell .macos p 11 := by
    change s.sp-96+80+8 = p.sp-96+88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w11 : t6.mem.canWrite (t6.sp+80+8) 8 = true := by
    rw [a11]
    exact (MemoryFrame.writeable save10.frame (cell .macos p 11) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 11) (by decide)))
  have save12 : Spills .macos p s t7.mem 12 := Spills.push g save11 (by decide) a11
    (show reg t6 28 = original s 11 from rfl)
  have ctx8 : reg t8 19 = p.ctx := e.ctx
  have load8 : t8.mem.canRead (reg t8 19+8) 8 = true := by
    rw [ctx8]
    exact save12.frame.readable _ _ (e.contextRead _ _ (contextCount g))
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) = ⟨plus p.entry 0,4,Operand.data .macosArm p 0 (.frame .write 0 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show s.sp = p.sp from e.sp,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,Operand.data .macosArm p 0 .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 8,4,Operand.data .macosArm p 0 (.frame .write 16 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev3 : observe t3 (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 12,4,Operand.data .macosArm p 0 (.frame .write 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev4 : observe t4 (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 16,4,Operand.data .macosArm p 0 (.frame .write 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev5 : observe t5 (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 20,4,Operand.data .macosArm p 0 (.frame .write 64 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,show t5.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev6 : observe t6 (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 24,4,Operand.data .macosArm p 0 (.frame .write 80 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,show t6.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev7 : observe t7 (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 28,4,Operand.data .macosArm p 0 .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 32,4,Operand.data .macosArm p 0 (.count .read 8)⟩ := by
    simp [observe,pc8,Operand.data,State.readReg64,MemWidth.bytes] <;> exact ctx8
  have ev9 : observe t9 (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) = ⟨plus p.entry 36,4,Operand.data .macosArm p 0 .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have ev10 : observe t10 (.cbz .W64 false (.gpr 20) 28) = ⟨plus p.entry 40,4,Operand.data .macosArm p 0 .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have cnt : t8.mem.read64 (p.ctx+8) = BitVec.ofNat 64 n :=
    (countSame g save12.frame).trans count
  have left : reg t10 20 = BitVec.ofNat 64 n := by
    change t8.mem.read64 (reg t8 19+8) = _
    rw [ctx8,cnt]
  have test : (reg t10 20 == 0#64) = decide (n = 0) := by
    rw [left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have branch : opb40000f4 t10 = {t10 with pc := dest .macos p n} := by
    unfold opb40000f4
    rw [test]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,pc10,plus,BitVec.add_assoc]
  refine ⟨t11,?_,?_⟩
  rotate_left
  ·
    unfold t11
    rw [branch]
    refine ⟨⟨⟨MemoryFrame.weaken save12.frame (fun _ h => .inl (.inl h)),
      MemoryFrame.weaken save12.frame (fun _ => Or.inl),save12.saved,e.live,?_,
      rfl,fun _ _ _ => rfl,rfl⟩,rfl,e.ctx,?_,(regPC t10 _ 20).trans left⟩,
      wordsKeep g (by decide) (MemoryFrame.weaken save12.frame (fun _ => Or.inl))⟩
    · change s.sp-96 = p.sp-96
      rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    · change reg s 0+16 = p.ctx+16
      rw [e.ctx]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ => Or.inl)) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) (by rfl) pc0 e.live (by intro h;cases h) ?_) ev0
  rw [opa9ba7bfd_eq _ s align0 w0 w1,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live (by intro h;cases h) ?_) ev1
  rw [op910003fd_eq _ t1,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) ⟨2,by decide⟩
    (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc2 e.live (by intro h;cases h) ?_) ev2
  rw [opa90153f3_eq _ t2 align2 w2 w3,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save4.frame (fun _ => Or.inl)) ⟨3,by decide⟩
    (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 e.live (by intro h;cases h) ?_) ev3
  rw [opa9025bf5_eq _ t3 align3 w4 w5,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) ⟨4,by decide⟩
    (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 e.live (by intro h;cases h) ?_) ev4
  rw [opa90363f7_eq _ t4 align4 w6 w7,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save8.frame (fun _ => Or.inl)) ⟨5,by decide⟩
    (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc5 e.live (by intro h;cases h) ?_) ev5
  rw [opa9046bf9_eq _ t5 align5 w8 w9,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save10.frame (fun _ => Or.inl)) ⟨6,by decide⟩
    (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc6 e.live (by intro h;cases h) ?_) ev6
  rw [opa90573fb_eq _ t6 align6 w10 w11,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨7,by decide⟩
    (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) (by rfl) pc7 e.live (by intro h;cases h) ?_) ev7
  rw [opaa0003f3_eq _ t7,step7]
  refine congrStep (bodyStep (t := t8) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨8,by decide⟩
    (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) (by rfl) pc8 e.live (by intro h;cases h) ?_) ev8
  rw [opf9400674_eq _ t8 load8,step8]
  refine congrStep (bodyStep (t := t9) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨9,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) (by rfl) pc9 e.live (by intro h;cases h) ?_) ev9
  rw [op91004275_eq _ t9,step9]
  refine congrStep (bodyStep (t := t10) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨10,by decide⟩
    (.cbz .W64 false (.gpr 20) 28) (by rfl) pc10 e.live (by intro h;cases h) ?_) ev10
  rw [opb40000f4_eq _ t10]
  exact .nil _

theorem setup_windows {l : Load .windowsArm} (e : Loaded .windows l p s) (bound : n ≤ 4)
    (count : s.mem.read64 (p.ctx+8) = BitVec.ofNat 64 n) : Started .windows p s n := by
  have g := e.geometry
  have save0 := Spills.start .windows p s
  let t1 : State := {s with
      sp := s.sp-96,
      mem := (s.mem.write64 (s.sp-96) (reg s 29)).write64 (s.sp-96+8) (reg s 30),
      pc := s.pc+4}
  have step0 : opa9ba7bfd s = t1 := rfl
  have pc0 : s.pc = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := t1.mem,
      pc := t1.pc+4}
  have step1 : op910003fd t1 = t2 := rfl
  have pc1 : t1.pc = plus p.entry 4 := by
    change s.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t2.mem.write64 (t2.sp+16) (reg t2 19)).write64 (t2.sp+16+8) (reg t2 20),
      pc := t2.pc+4}
  have step2 : opa90153f3 t2 = t3 := rfl
  have pc2 : t2.pc = plus p.entry 8 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t3.mem.write64 (t3.sp+32) (reg t3 21)).write64 (t3.sp+32+8) (reg t3 22),
      pc := t3.pc+4}
  have step3 : opa9025bf5 t3 = t4 := rfl
  have pc3 : t3.pc = plus p.entry 12 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t4.mem.write64 (t4.sp+48) (reg t4 23)).write64 (t4.sp+48+8) (reg t4 24),
      pc := t4.pc+4}
  have step4 : opa90363f7 t4 = t5 := rfl
  have pc4 : t4.pc = plus p.entry 16 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t5.mem.write64 (t5.sp+64) (reg t5 25)).write64 (t5.sp+64+8) (reg t5 26),
      pc := t5.pc+4}
  have step5 : opa9046bf9 t5 = t6 := rfl
  have pc5 : t5.pc = plus p.entry 20 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : State := {s with
      sp := s.sp-96,
      regs := s.regs.write 29 (s.sp-96),
      mem := (t6.mem.write64 (t6.sp+80) (reg t6 27)).write64 (t6.sp+80+8) (reg t6 28),
      pc := t6.pc+4}
  have step6 : opa90573fb t6 = t7 := rfl
  have pc6 : t6.pc = plus p.entry 24 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : State := {s with
      sp := s.sp-96,
      regs := t7.regs.write 19 (reg t7 0),
      mem := t7.mem,
      pc := t7.pc+4}
  have step7 : opaa0003f3 t7 = t8 := rfl
  have pc7 : t7.pc = plus p.entry 28 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 : State := {s with
      sp := s.sp-96,
      regs := t8.regs.write 20 (t8.mem.read64 (reg t8 19+8)),
      mem := t7.mem,
      pc := t8.pc+4}
  have step8 : opf9400674 t8 = t9 := rfl
  have pc8 : t8.pc = plus p.entry 32 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 : State := {s with
      sp := s.sp-96,
      regs := t9.regs.write 21 (reg t9 19+16),
      mem := t7.mem,
      pc := t9.pc+4}
  have step9 : op91004275 t9 = t10 := rfl
  have pc9 : t9.pc = plus p.entry 36 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := opb4000134 t10
  have pc10 : t10.pc = plus p.entry 40 := by
    change t9.pc+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have align0 : s.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [e.sp];simpa [profile,Profile.stack] using g.align)
  have a0 : s.sp-96 = cell .windows p 0 := by
    change s.sp-96 = p.sp-96+0
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w0 : s.mem.canWrite (s.sp-96) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable save0.frame (cell .windows p 0) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 0) (by decide)))
  have save1 := Spills.push g save0 (by decide) a0
    (show reg s 29 = original s 0 from rfl)
  have a1 : s.sp-96+8 = cell .windows p 1 := by
    change s.sp-96+8 = p.sp-96+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w1 : s.mem.canWrite (s.sp-96+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable save0.frame (cell .windows p 1) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 1) (by decide)))
  have save2 : Spills .windows p s t1.mem 2 := Spills.push g save1 (by decide) a1
    (show reg s 30 = original s 1 from rfl)
  have align2 : t2.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a2 : t2.sp+16 = cell .windows p 2 := by
    change s.sp-96+16 = p.sp-96+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w2 : t2.mem.canWrite (t2.sp+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable save2.frame (cell .windows p 2) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 2) (by decide)))
  have save3 := Spills.push g save2 (by decide) a2
    (show reg t2 19 = original s 2 from rfl)
  have a3 : t2.sp+16+8 = cell .windows p 3 := by
    change s.sp-96+16+8 = p.sp-96+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w3 : t2.mem.canWrite (t2.sp+16+8) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable save2.frame (cell .windows p 3) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 3) (by decide)))
  have save4 : Spills .windows p s t3.mem 4 := Spills.push g save3 (by decide) a3
    (show reg t2 20 = original s 3 from rfl)
  have align3 : t3.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a4 : t3.sp+32 = cell .windows p 4 := by
    change s.sp-96+32 = p.sp-96+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w4 : t3.mem.canWrite (t3.sp+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable save4.frame (cell .windows p 4) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 4) (by decide)))
  have save5 := Spills.push g save4 (by decide) a4
    (show reg t3 21 = original s 4 from rfl)
  have a5 : t3.sp+32+8 = cell .windows p 5 := by
    change s.sp-96+32+8 = p.sp-96+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w5 : t3.mem.canWrite (t3.sp+32+8) 8 = true := by
    rw [a5]
    exact (MemoryFrame.writeable save4.frame (cell .windows p 5) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 5) (by decide)))
  have save6 : Spills .windows p s t4.mem 6 := Spills.push g save5 (by decide) a5
    (show reg t3 22 = original s 5 from rfl)
  have align4 : t4.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a6 : t4.sp+48 = cell .windows p 6 := by
    change s.sp-96+48 = p.sp-96+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w6 : t4.mem.canWrite (t4.sp+48) 8 = true := by
    rw [a6]
    exact (MemoryFrame.writeable save6.frame (cell .windows p 6) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 6) (by decide)))
  have save7 := Spills.push g save6 (by decide) a6
    (show reg t4 23 = original s 6 from rfl)
  have a7 : t4.sp+48+8 = cell .windows p 7 := by
    change s.sp-96+48+8 = p.sp-96+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w7 : t4.mem.canWrite (t4.sp+48+8) 8 = true := by
    rw [a7]
    exact (MemoryFrame.writeable save6.frame (cell .windows p 7) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 7) (by decide)))
  have save8 : Spills .windows p s t5.mem 8 := Spills.push g save7 (by decide) a7
    (show reg t4 24 = original s 7 from rfl)
  have align5 : t5.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a8 : t5.sp+64 = cell .windows p 8 := by
    change s.sp-96+64 = p.sp-96+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w8 : t5.mem.canWrite (t5.sp+64) 8 = true := by
    rw [a8]
    exact (MemoryFrame.writeable save8.frame (cell .windows p 8) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 8) (by decide)))
  have save9 := Spills.push g save8 (by decide) a8
    (show reg t5 25 = original s 8 from rfl)
  have a9 : t5.sp+64+8 = cell .windows p 9 := by
    change s.sp-96+64+8 = p.sp-96+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w9 : t5.mem.canWrite (t5.sp+64+8) 8 = true := by
    rw [a9]
    exact (MemoryFrame.writeable save8.frame (cell .windows p 9) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 9) (by decide)))
  have save10 : Spills .windows p s t6.mem 10 := Spills.push g save9 (by decide) a9
    (show reg t5 26 = original s 9 from rfl)
  have align6 : t6.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by change (s.sp-96).toNat % 16 = 0;rw [e.sp];simpa [Key.frame,profile,frameSize] using alignedFrame g)
  have a10 : t6.sp+80 = cell .windows p 10 := by
    change s.sp-96+80 = p.sp-96+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w10 : t6.mem.canWrite (t6.sp+80) 8 = true := by
    rw [a10]
    exact (MemoryFrame.writeable save10.frame (cell .windows p 10) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 10) (by decide)))
  have save11 := Spills.push g save10 (by decide) a10
    (show reg t6 27 = original s 10 from rfl)
  have a11 : t6.sp+80+8 = cell .windows p 11 := by
    change s.sp-96+80+8 = p.sp-96+88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have w11 : t6.mem.canWrite (t6.sp+80+8) 8 = true := by
    rw [a11]
    exact (MemoryFrame.writeable save10.frame (cell .windows p 11) 8).trans
      (e.stackWrite _ _ (cellRoom g (i := 11) (by decide)))
  have save12 : Spills .windows p s t7.mem 12 := Spills.push g save11 (by decide) a11
    (show reg t6 28 = original s 11 from rfl)
  have ctx8 : reg t8 19 = p.ctx := e.ctx
  have load8 : t8.mem.canRead (reg t8 19+8) 8 = true := by
    rw [ctx8]
    exact save12.frame.readable _ _ (e.contextRead _ _ (contextCount g))
  have ev0 : observe s (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) = ⟨plus p.entry 0,4,Operand.data .windowsArm p 0 (.frame .write 0 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show s.sp = p.sp from e.sp,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) = ⟨plus p.entry 4,4,Operand.data .windowsArm p 0 .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) = ⟨plus p.entry 8,4,Operand.data .windowsArm p 0 (.frame .write 16 16)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev3 : observe t3 (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) = ⟨plus p.entry 12,4,Operand.data .windowsArm p 0 (.frame .write 32 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev4 : observe t4 (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) = ⟨plus p.entry 16,4,Operand.data .windowsArm p 0 (.frame .write 48 16)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev5 : observe t5 (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) = ⟨plus p.entry 20,4,Operand.data .windowsArm p 0 (.frame .write 64 16)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,show t5.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev6 : observe t6 (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) = ⟨plus p.entry 24,4,Operand.data .windowsArm p 0 (.frame .write 80 16)⟩ := by
    simp [observe,pc6,Operand.data,State.readReg64,MemWidth.bytes,show t6.sp = p.sp-96 from (congrArg (fun x : Word => x-96) e.sp),Key.frame,frameSize,plus,BitVec.sub_eq_add_neg]
  have ev7 : observe t7 (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 28,4,Operand.data .windowsArm p 0 .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 32,4,Operand.data .windowsArm p 0 (.count .read 8)⟩ := by
    simp [observe,pc8,Operand.data,State.readReg64,MemWidth.bytes] <;> exact ctx8
  have ev9 : observe t9 (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) = ⟨plus p.entry 36,4,Operand.data .windowsArm p 0 .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have ev10 : observe t10 (.cbz .W64 false (.gpr 20) 36) = ⟨plus p.entry 40,4,Operand.data .windowsArm p 0 .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have cnt : t8.mem.read64 (p.ctx+8) = BitVec.ofNat 64 n :=
    (countSame g save12.frame).trans count
  have left : reg t10 20 = BitVec.ofNat 64 n := by
    change t8.mem.read64 (reg t8 19+8) = _
    rw [ctx8,cnt]
  have test : (reg t10 20 == 0#64) = decide (n = 0) := by
    rw [left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have branch : opb4000134 t10 = {t10 with pc := dest .windows p n} := by
    unfold opb4000134
    rw [test]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,pc10,plus,BitVec.add_assoc]
  refine ⟨t11,?_,?_⟩
  rotate_left
  ·
    unfold t11
    rw [branch]
    refine ⟨⟨⟨MemoryFrame.weaken save12.frame (fun _ h => .inl (.inl h)),
      MemoryFrame.weaken save12.frame (fun _ => Or.inl),save12.saved,e.live,?_,
      rfl,fun _ _ _ => rfl,rfl⟩,rfl,e.ctx,?_,(regPC t10 _ 20).trans left⟩,
      wordsKeep g (by decide) (MemoryFrame.weaken save12.frame (fun _ => Or.inl))⟩
    · change s.sp-96 = p.sp-96
      rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    · change reg s 0+16 = p.ctx+16
      rw [e.ctx]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ => Or.inl)) ⟨0,by decide⟩
    (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))) (by rfl) pc0 e.live (by intro h;cases h) ?_) ev0
  rw [opa9ba7bfd_eq _ s align0 w0 w1,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) ⟨1,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by rfl) pc1 e.live (by intro h;cases h) ?_) ev1
  rw [op910003fd_eq _ t1,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) ⟨2,by decide⟩
    (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by rfl) pc2 e.live (by intro h;cases h) ?_) ev2
  rw [opa90153f3_eq _ t2 align2 w2 w3,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save4.frame (fun _ => Or.inl)) ⟨3,by decide⟩
    (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by rfl) pc3 e.live (by intro h;cases h) ?_) ev3
  rw [opa9025bf5_eq _ t3 align3 w4 w5,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) ⟨4,by decide⟩
    (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) (by rfl) pc4 e.live (by intro h;cases h) ?_) ev4
  rw [opa90363f7_eq _ t4 align4 w6 w7,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save8.frame (fun _ => Or.inl)) ⟨5,by decide⟩
    (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) (by rfl) pc5 e.live (by intro h;cases h) ?_) ev5
  rw [opa9046bf9_eq _ t5 align5 w8 w9,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save10.frame (fun _ => Or.inl)) ⟨6,by decide⟩
    (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) (by rfl) pc6 e.live (by intro h;cases h) ?_) ev6
  rw [opa90573fb_eq _ t6 align6 w10 w11,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨7,by decide⟩
    (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0) (by rfl) pc7 e.live (by intro h;cases h) ?_) ev7
  rw [opaa0003f3_eq _ t7,step7]
  refine congrStep (bodyStep (t := t8) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨8,by decide⟩
    (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 8)) (by rfl) pc8 e.live (by intro h;cases h) ?_) ev8
  rw [opf9400674_eq _ t8 load8,step8]
  refine congrStep (bodyStep (t := t9) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨9,by decide⟩
    (.addSubImm .W64 .ADD (.gpr 21) (.gpr 19) 16 false) (by rfl) pc9 e.live (by intro h;cases h) ?_) ev9
  rw [op91004275_eq _ t9,step9]
  refine congrStep (bodyStep (t := t10) e (MemoryFrame.weaken save12.frame (fun _ => Or.inl)) ⟨10,by decide⟩
    (.cbz .W64 false (.gpr 20) 36) (by rfl) pc10 e.live (by intro h;cases h) ?_) ev10
  rw [opb4000134_eq _ t10]
  exact .nil _


end Quic.ShellClose.ARM64
