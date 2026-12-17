import Proofs.QuicShellReceiveX86Saved

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem setup_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s) :
    ∃ t, Segment (engine .linux p env) p.ret s ((Receive.beginPlan p .linuxX86).take 8) t ∧
      Stable .linux p s t ∧ t.rip = plus p.entry 17 ∧
      t.regs.rbx = p.arg ∧ t.regs.rsi = p.list ∧ Before .linux p s.mem t.mem := by
  have g := e.geometry
  have save0 := Spills.start .linux p s
  let t1 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8},
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.rbx),
      rip := s.rip+1}
  have step0 : op53 s = t1 := rfl
  have pc0 : s.rip = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8},
      mem := t1.mem.writeSize .q (t1.regs.rsp-8) (t1.regs.rbp),
      rip := t1.rip+1}
  have step1 : op55 t1 = t2 := rfl
  have pc1 : t1.rip = plus p.entry 1 := by
    change s.rip+1 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8},
      mem := t2.mem.writeSize .q (t2.regs.rsp-8) (t2.regs.r12),
      rip := t2.rip+2}
  have step2 : op4154 t2 = t3 := rfl
  have pc2 : t2.rip = plus p.entry 2 := by
    change t1.rip+1 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8},
      mem := t3.mem.writeSize .q (t3.regs.rsp-8) (t3.regs.r13),
      rip := t3.rip+2}
  have step3 : op4155 t3 = t4 := rfl
  have pc3 : t3.rip = plus p.entry 4 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8},
      mem := t4.mem.writeSize .q (t4.regs.rsp-8) (t4.regs.r14),
      rip := t4.rip+2}
  have step4 : op4156 t4 = t5 := rfl
  have pc4 : t4.rip = plus p.entry 6 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8},
      mem := t5.mem.writeSize .q (t5.regs.rsp-8) (t5.regs.r15),
      rip := t5.rip+2}
  have step5 : op4157 t5 = t6 := rfl
  have pc5 : t5.rip = plus p.entry 8 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t6.rip+4}
  have step6 : op4883ec28 t6 = t7 := rfl
  have pc6 : t6.rip = plus p.entry 10 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40, rbx := s.regs.rdi},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t7.rip+3}
  have step7 : op4889fb t7 = t8 := rfl
  have pc7 : t7.rip = plus p.entry 14 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have a0 : s.regs.rsp-8 = cell .linux p 0 := by
    change s.regs.rsp-8 = p.sp-88+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save1 : Spills .linux p s t1.mem 1 := Spills.push g save0 (by decide) a0
    (show s.regs.rbx = original s 0 from rfl)
  have a1 : t1.regs.rsp-8 = cell .linux p 1 := by
    change s.regs.rsp-8-8 = p.sp-88+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save2 : Spills .linux p s t2.mem 2 := Spills.push g save1 (by decide) a1
    (show t1.regs.rbp = original s 1 from rfl)
  have a2 : t2.regs.rsp-8 = cell .linux p 2 := by
    change s.regs.rsp-8-8-8 = p.sp-88+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save3 : Spills .linux p s t3.mem 3 := Spills.push g save2 (by decide) a2
    (show t2.regs.r12 = original s 2 from rfl)
  have a3 : t3.regs.rsp-8 = cell .linux p 3 := by
    change s.regs.rsp-8-8-8-8 = p.sp-88+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save4 : Spills .linux p s t4.mem 4 := Spills.push g save3 (by decide) a3
    (show t3.regs.r13 = original s 3 from rfl)
  have a4 : t4.regs.rsp-8 = cell .linux p 4 := by
    change s.regs.rsp-8-8-8-8-8 = p.sp-88+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save5 : Spills .linux p s t5.mem 5 := Spills.push g save4 (by decide) a4
    (show t4.regs.r14 = original s 4 from rfl)
  have a5 : t5.regs.rsp-8 = cell .linux p 5 := by
    change s.regs.rsp-8-8-8-8-8-8 = p.sp-88+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save6 : Spills .linux p s t6.mem 6 := Spills.push g save5 (by decide) a5
    (show t5.regs.r15 = original s 5 from rfl)
  have ev0 : observe s ⟨.push .q (.reg .rbx), 1⟩ = ⟨plus p.entry 0,1,Operand.data .receive .linuxX86 p (.frame .write 80 8)⟩ := by
    simp only [observe,pc0,Operand.data];rw [a0] <;> rfl
  have ev1 : observe t1 ⟨.push .q (.reg .rbp), 1⟩ = ⟨plus p.entry 1,1,Operand.data .receive .linuxX86 p (.frame .write 72 8)⟩ := by
    simp only [observe,pc1,Operand.data];rw [a1] <;> rfl
  have ev2 : observe t2 ⟨.push .q (.reg .r12), 2⟩ = ⟨plus p.entry 2,2,Operand.data .receive .linuxX86 p (.frame .write 64 8)⟩ := by
    simp only [observe,pc2,Operand.data];rw [a2] <;> rfl
  have ev3 : observe t3 ⟨.push .q (.reg .r13), 2⟩ = ⟨plus p.entry 4,2,Operand.data .receive .linuxX86 p (.frame .write 56 8)⟩ := by
    simp only [observe,pc3,Operand.data];rw [a3] <;> rfl
  have ev4 : observe t4 ⟨.push .q (.reg .r14), 2⟩ = ⟨plus p.entry 6,2,Operand.data .receive .linuxX86 p (.frame .write 48 8)⟩ := by
    simp only [observe,pc4,Operand.data];rw [a4] <;> rfl
  have ev5 : observe t5 ⟨.push .q (.reg .r15), 2⟩ = ⟨plus p.entry 8,2,Operand.data .receive .linuxX86 p (.frame .write 40 8)⟩ := by
    simp only [observe,pc5,Operand.data];rw [a5] <;> rfl
  have ev6 : observe t6 ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ = ⟨plus p.entry 10,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have ev7 : observe t7 ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ = ⟨plus p.entry 14,3,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  refine ⟨t8,?_,⟨MemoryFrame.weaken save6.frame (fun _ h => .inl h),
    save6.saved,e.live,?_,e.df,rfl,rfl,rfl⟩,?_,e.arg,e.list,save6.frame⟩
  rotate_left
  · change s.regs.rsp-8-8-8-8-8-8-40 = p.sp-88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · change t7.rip+3 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ h => .inl h)) 0 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbx), 1⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op53_eq s e.live,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save1.frame (fun _ h => .inl h)) 1 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbp), 1⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op55_eq t1 e.live,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) 2 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r12), 2⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op4154_eq t2 e.live,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save3.frame (fun _ h => .inl h)) 4 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r13), 2⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op4155_eq t3 e.live,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save4.frame (fun _ h => .inl h)) 6 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r14), 2⟩ (by rfl) pc4 e.live ?_) ev4
  rw [op4156_eq t4 e.live,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save5.frame (fun _ h => .inl h)) 8 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r15), 2⟩ (by rfl) pc5 e.live ?_) ev5
  rw [op4157_eq t5 e.live,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) 10 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (by rfl) pc6 e.live ?_) ev6
  rw [op4883ec28_eq t6 e.live,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) 14 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (by rfl) pc7 e.live ?_) ev7
  rw [op4889fb_eq t7 e.live,step7]
  exact .nil _

theorem setup_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s) :
    ∃ t, Segment (engine .macos p env) p.ret s ((Receive.beginPlan p .macosX86).take 8) t ∧
      Stable .macos p s t ∧ t.rip = plus p.entry 17 ∧
      t.regs.rbx = p.arg ∧ t.regs.rsi = p.list ∧ Before .macos p s.mem t.mem := by
  have g := e.geometry
  have save0 := Spills.start .macos p s
  let t1 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8},
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.rbx),
      rip := s.rip+1}
  have step0 : op53 s = t1 := rfl
  have pc0 : s.rip = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8},
      mem := t1.mem.writeSize .q (t1.regs.rsp-8) (t1.regs.rbp),
      rip := t1.rip+1}
  have step1 : op55 t1 = t2 := rfl
  have pc1 : t1.rip = plus p.entry 1 := by
    change s.rip+1 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8},
      mem := t2.mem.writeSize .q (t2.regs.rsp-8) (t2.regs.r12),
      rip := t2.rip+2}
  have step2 : op4154 t2 = t3 := rfl
  have pc2 : t2.rip = plus p.entry 2 := by
    change t1.rip+1 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8},
      mem := t3.mem.writeSize .q (t3.regs.rsp-8) (t3.regs.r13),
      rip := t3.rip+2}
  have step3 : op4155 t3 = t4 := rfl
  have pc3 : t3.rip = plus p.entry 4 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8},
      mem := t4.mem.writeSize .q (t4.regs.rsp-8) (t4.regs.r14),
      rip := t4.rip+2}
  have step4 : op4156 t4 = t5 := rfl
  have pc4 : t4.rip = plus p.entry 6 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8},
      mem := t5.mem.writeSize .q (t5.regs.rsp-8) (t5.regs.r15),
      rip := t5.rip+2}
  have step5 : op4157 t5 = t6 := rfl
  have pc5 : t5.rip = plus p.entry 8 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t6.rip+4}
  have step6 : op4883ec28 t6 = t7 := rfl
  have pc6 : t6.rip = plus p.entry 10 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40, rbx := s.regs.rdi},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t7.rip+3}
  have step7 : op4889fb t7 = t8 := rfl
  have pc7 : t7.rip = plus p.entry 14 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have a0 : s.regs.rsp-8 = cell .macos p 0 := by
    change s.regs.rsp-8 = p.sp-88+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save1 : Spills .macos p s t1.mem 1 := Spills.push g save0 (by decide) a0
    (show s.regs.rbx = original s 0 from rfl)
  have a1 : t1.regs.rsp-8 = cell .macos p 1 := by
    change s.regs.rsp-8-8 = p.sp-88+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save2 : Spills .macos p s t2.mem 2 := Spills.push g save1 (by decide) a1
    (show t1.regs.rbp = original s 1 from rfl)
  have a2 : t2.regs.rsp-8 = cell .macos p 2 := by
    change s.regs.rsp-8-8-8 = p.sp-88+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save3 : Spills .macos p s t3.mem 3 := Spills.push g save2 (by decide) a2
    (show t2.regs.r12 = original s 2 from rfl)
  have a3 : t3.regs.rsp-8 = cell .macos p 3 := by
    change s.regs.rsp-8-8-8-8 = p.sp-88+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save4 : Spills .macos p s t4.mem 4 := Spills.push g save3 (by decide) a3
    (show t3.regs.r13 = original s 3 from rfl)
  have a4 : t4.regs.rsp-8 = cell .macos p 4 := by
    change s.regs.rsp-8-8-8-8-8 = p.sp-88+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save5 : Spills .macos p s t5.mem 5 := Spills.push g save4 (by decide) a4
    (show t4.regs.r14 = original s 4 from rfl)
  have a5 : t5.regs.rsp-8 = cell .macos p 5 := by
    change s.regs.rsp-8-8-8-8-8-8 = p.sp-88+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save6 : Spills .macos p s t6.mem 6 := Spills.push g save5 (by decide) a5
    (show t5.regs.r15 = original s 5 from rfl)
  have ev0 : observe s ⟨.push .q (.reg .rbx), 1⟩ = ⟨plus p.entry 0,1,Operand.data .receive .macosX86 p (.frame .write 80 8)⟩ := by
    simp only [observe,pc0,Operand.data];rw [a0] <;> rfl
  have ev1 : observe t1 ⟨.push .q (.reg .rbp), 1⟩ = ⟨plus p.entry 1,1,Operand.data .receive .macosX86 p (.frame .write 72 8)⟩ := by
    simp only [observe,pc1,Operand.data];rw [a1] <;> rfl
  have ev2 : observe t2 ⟨.push .q (.reg .r12), 2⟩ = ⟨plus p.entry 2,2,Operand.data .receive .macosX86 p (.frame .write 64 8)⟩ := by
    simp only [observe,pc2,Operand.data];rw [a2] <;> rfl
  have ev3 : observe t3 ⟨.push .q (.reg .r13), 2⟩ = ⟨plus p.entry 4,2,Operand.data .receive .macosX86 p (.frame .write 56 8)⟩ := by
    simp only [observe,pc3,Operand.data];rw [a3] <;> rfl
  have ev4 : observe t4 ⟨.push .q (.reg .r14), 2⟩ = ⟨plus p.entry 6,2,Operand.data .receive .macosX86 p (.frame .write 48 8)⟩ := by
    simp only [observe,pc4,Operand.data];rw [a4] <;> rfl
  have ev5 : observe t5 ⟨.push .q (.reg .r15), 2⟩ = ⟨plus p.entry 8,2,Operand.data .receive .macosX86 p (.frame .write 40 8)⟩ := by
    simp only [observe,pc5,Operand.data];rw [a5] <;> rfl
  have ev6 : observe t6 ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ = ⟨plus p.entry 10,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have ev7 : observe t7 ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ = ⟨plus p.entry 14,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  refine ⟨t8,?_,⟨MemoryFrame.weaken save6.frame (fun _ h => .inl h),
    save6.saved,e.live,?_,e.df,rfl,rfl,rfl⟩,?_,e.arg,e.list,save6.frame⟩
  rotate_left
  · change s.regs.rsp-8-8-8-8-8-8-40 = p.sp-88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · change t7.rip+3 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ h => .inl h)) 0 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbx), 1⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op53_eq s e.live,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save1.frame (fun _ h => .inl h)) 1 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbp), 1⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op55_eq t1 e.live,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) 2 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r12), 2⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op4154_eq t2 e.live,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save3.frame (fun _ h => .inl h)) 4 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r13), 2⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op4155_eq t3 e.live,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save4.frame (fun _ h => .inl h)) 6 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r14), 2⟩ (by rfl) pc4 e.live ?_) ev4
  rw [op4156_eq t4 e.live,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save5.frame (fun _ h => .inl h)) 8 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r15), 2⟩ (by rfl) pc5 e.live ?_) ev5
  rw [op4157_eq t5 e.live,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) 10 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (by rfl) pc6 e.live ?_) ev6
  rw [op4883ec28_eq t6 e.live,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) 14 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (by rfl) pc7 e.live ?_) ev7
  rw [op4889fb_eq t7 e.live,step7]
  exact .nil _

theorem setup_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s) :
    ∃ t, Segment (engine .windows p env) p.ret s ((Receive.beginPlan p .windowsX86).take 8) t ∧
      Stable .windows p s t ∧ t.rip = plus p.entry 17 ∧
      t.regs.rbx = p.arg ∧ t.regs.rsi = p.list ∧ Before .windows p s.mem t.mem := by
  have g := e.geometry
  have save0 := Spills.start .windows p s
  let t1 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8},
      mem := s.mem.writeSize .q (s.regs.rsp-8) (s.regs.rbx),
      rip := s.rip+1}
  have step0 : op53 s = t1 := rfl
  have pc0 : s.rip = plus p.entry 0 := by simpa [plus] using e.pc
  let t2 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8},
      mem := t1.mem.writeSize .q (t1.regs.rsp-8) (t1.regs.rbp),
      rip := t1.rip+1}
  have step1 : op55 t1 = t2 := rfl
  have pc1 : t1.rip = plus p.entry 1 := by
    change s.rip+1 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8},
      mem := t2.mem.writeSize .q (t2.regs.rsp-8) (t2.regs.r12),
      rip := t2.rip+2}
  have step2 : op4154 t2 = t3 := rfl
  have pc2 : t2.rip = plus p.entry 2 := by
    change t1.rip+1 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8},
      mem := t3.mem.writeSize .q (t3.regs.rsp-8) (t3.regs.r13),
      rip := t3.rip+2}
  have step3 : op4155 t3 = t4 := rfl
  have pc3 : t3.rip = plus p.entry 4 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8},
      mem := t4.mem.writeSize .q (t4.regs.rsp-8) (t4.regs.r14),
      rip := t4.rip+2}
  have step4 : op4156 t4 = t5 := rfl
  have pc4 : t4.rip = plus p.entry 6 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8},
      mem := t5.mem.writeSize .q (t5.regs.rsp-8) (t5.regs.r15),
      rip := t5.rip+2}
  have step5 : op4157 t5 = t6 := rfl
  have pc5 : t5.rip = plus p.entry 8 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-88},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 88 s.flags,
      rip := t6.rip+4}
  have step6 : op4883ec58 t6 = t7 := rfl
  have pc6 : t6.rip = plus p.entry 10 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-88, rbx := s.regs.rdi},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 88 s.flags,
      rip := t7.rip+3}
  have step7 : op4889fb t7 = t8 := rfl
  have pc7 : t7.rip = plus p.entry 14 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have a0 : s.regs.rsp-8 = cell .windows p 0 := by
    change s.regs.rsp-8 = p.sp-136+128
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save1 : Spills .windows p s t1.mem 1 := Spills.push g save0 (by decide) a0
    (show s.regs.rbx = original s 0 from rfl)
  have a1 : t1.regs.rsp-8 = cell .windows p 1 := by
    change s.regs.rsp-8-8 = p.sp-136+120
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save2 : Spills .windows p s t2.mem 2 := Spills.push g save1 (by decide) a1
    (show t1.regs.rbp = original s 1 from rfl)
  have a2 : t2.regs.rsp-8 = cell .windows p 2 := by
    change s.regs.rsp-8-8-8 = p.sp-136+112
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save3 : Spills .windows p s t3.mem 3 := Spills.push g save2 (by decide) a2
    (show t2.regs.r12 = original s 2 from rfl)
  have a3 : t3.regs.rsp-8 = cell .windows p 3 := by
    change s.regs.rsp-8-8-8-8 = p.sp-136+104
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save4 : Spills .windows p s t4.mem 4 := Spills.push g save3 (by decide) a3
    (show t3.regs.r13 = original s 3 from rfl)
  have a4 : t4.regs.rsp-8 = cell .windows p 4 := by
    change s.regs.rsp-8-8-8-8-8 = p.sp-136+96
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save5 : Spills .windows p s t5.mem 5 := Spills.push g save4 (by decide) a4
    (show t4.regs.r14 = original s 4 from rfl)
  have a5 : t5.regs.rsp-8 = cell .windows p 5 := by
    change s.regs.rsp-8-8-8-8-8-8 = p.sp-136+88
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save6 : Spills .windows p s t6.mem 6 := Spills.push g save5 (by decide) a5
    (show t5.regs.r15 = original s 5 from rfl)
  have ev0 : observe s ⟨.push .q (.reg .rbx), 1⟩ = ⟨plus p.entry 0,1,Operand.data .receive .windowsX86 p (.frame .write 128 8)⟩ := by
    simp only [observe,pc0,Operand.data];rw [a0] <;> rfl
  have ev1 : observe t1 ⟨.push .q (.reg .rbp), 1⟩ = ⟨plus p.entry 1,1,Operand.data .receive .windowsX86 p (.frame .write 120 8)⟩ := by
    simp only [observe,pc1,Operand.data];rw [a1] <;> rfl
  have ev2 : observe t2 ⟨.push .q (.reg .r12), 2⟩ = ⟨plus p.entry 2,2,Operand.data .receive .windowsX86 p (.frame .write 112 8)⟩ := by
    simp only [observe,pc2,Operand.data];rw [a2] <;> rfl
  have ev3 : observe t3 ⟨.push .q (.reg .r13), 2⟩ = ⟨plus p.entry 4,2,Operand.data .receive .windowsX86 p (.frame .write 104 8)⟩ := by
    simp only [observe,pc3,Operand.data];rw [a3] <;> rfl
  have ev4 : observe t4 ⟨.push .q (.reg .r14), 2⟩ = ⟨plus p.entry 6,2,Operand.data .receive .windowsX86 p (.frame .write 96 8)⟩ := by
    simp only [observe,pc4,Operand.data];rw [a4] <;> rfl
  have ev5 : observe t5 ⟨.push .q (.reg .r15), 2⟩ = ⟨plus p.entry 8,2,Operand.data .receive .windowsX86 p (.frame .write 88 8)⟩ := by
    simp only [observe,pc5,Operand.data];rw [a5] <;> rfl
  have ev6 : observe t6 ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ = ⟨plus p.entry 10,4,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have ev7 : observe t7 ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ = ⟨plus p.entry 14,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  refine ⟨t8,?_,⟨MemoryFrame.weaken save6.frame (fun _ h => .inl h),
    save6.saved,e.live,?_,e.df,rfl,rfl,rfl⟩,?_,e.arg,e.list,save6.frame⟩
  rotate_left
  · change s.regs.rsp-8-8-8-8-8-8-88 = p.sp-136
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · change t7.rip+3 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ h => .inl h)) 0 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbx), 1⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op53_eq s e.live,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save1.frame (fun _ h => .inl h)) 1 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbp), 1⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op55_eq t1 e.live,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ h => .inl h)) 2 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r12), 2⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op4154_eq t2 e.live,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save3.frame (fun _ h => .inl h)) 4 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r13), 2⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op4155_eq t3 e.live,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save4.frame (fun _ h => .inl h)) 6 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r14), 2⟩ (by rfl) pc4 e.live ?_) ev4
  rw [op4156_eq t4 e.live,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save5.frame (fun _ h => .inl h)) 8 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r15), 2⟩ (by rfl) pc5 e.live ?_) ev5
  rw [op4157_eq t5 e.live,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) 10 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ (by rfl) pc6 e.live ?_) ev6
  rw [op4883ec58_eq t6 e.live,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save6.frame (fun _ h => .inl h)) 14 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (by rfl) pc7 e.live ?_) ev7
  rw [op4889fb_eq t7 e.live,step7]
  exact .nil _

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
