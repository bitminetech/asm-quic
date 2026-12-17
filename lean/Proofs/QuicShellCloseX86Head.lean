import Proofs.QuicShellCloseX86Saved

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 750000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem lowResult (v : Val) : Value.trunc .d v = (v.setWidth 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (v &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change v.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

def Started (os : OS) (p : Key) (s : Cpu) (n : Nat) := ∃ t,
    Segment (engine os p) p.ret s (headPlan p (profile os)) t ∧
    LoopState os p s n 0 n t ∧ (model os).Keeps p 0 s t

theorem setup_linux {l : Load .linuxX86} (e : Loaded .linux l p s) (bound : n ≤ 4)
    (count : s.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 n) : Started .linux p s n := by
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
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t6.rip+4}
  have step6 : op4883ec08 t6 = t7 := rfl
  have pc6 : t6.rip = plus p.entry 10 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8, r12 := s.regs.rdi},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t7.rip+3}
  have step7 : op4989fc t7 = t8 := rfl
  have pc7 : t7.rip = plus p.entry 14 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8, r12 := s.regs.rdi, rbp := Value.trunc .d (t6.mem.readSize .d (s.regs.rdi+8))},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t8.rip+3}
  have step8 : op8b6f08 t8 = t9 := rfl
  have pc8 : t8.rip = plus p.entry 17 := by
    change t7.rip+3 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8, r12 := s.regs.rdi, rbp := Value.trunc .d (t6.mem.readSize .d (s.regs.rdi+8)), rbx := s.regs.rdi+16},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t9.rip+4}
  have step9 : op488d5f10 t9 = t10 := rfl
  have pc9 : t9.rip = plus p.entry 20 := by
    change t8.rip+3 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := op85ed t10
  have pc10 : t10.rip = plus p.entry 24 := by
    change t9.rip+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  let t12 := op7416 t11
  have pc11 : t11.rip = plus p.entry 26 := by
    change t10.rip+2 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have a0 : s.regs.rsp-8 = cell .linux p 0 := by
    change s.regs.rsp-8 = p.sp-56+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save1 : Spills .linux p s t1.mem 1 := Spills.push g save0 (by decide) a0
    (show s.regs.rbx = original s 0 from rfl)
  have a1 : t1.regs.rsp-8 = cell .linux p 1 := by
    change s.regs.rsp-8-8 = p.sp-56+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save2 : Spills .linux p s t2.mem 2 := Spills.push g save1 (by decide) a1
    (show t1.regs.rbp = original s 1 from rfl)
  have a2 : t2.regs.rsp-8 = cell .linux p 2 := by
    change s.regs.rsp-8-8-8 = p.sp-56+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save3 : Spills .linux p s t3.mem 3 := Spills.push g save2 (by decide) a2
    (show t2.regs.r12 = original s 2 from rfl)
  have a3 : t3.regs.rsp-8 = cell .linux p 3 := by
    change s.regs.rsp-8-8-8-8 = p.sp-56+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save4 : Spills .linux p s t4.mem 4 := Spills.push g save3 (by decide) a3
    (show t3.regs.r13 = original s 3 from rfl)
  have a4 : t4.regs.rsp-8 = cell .linux p 4 := by
    change s.regs.rsp-8-8-8-8-8 = p.sp-56+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save5 : Spills .linux p s t5.mem 5 := Spills.push g save4 (by decide) a4
    (show t4.regs.r14 = original s 4 from rfl)
  have a5 : t5.regs.rsp-8 = cell .linux p 5 := by
    change s.regs.rsp-8-8-8-8-8-8 = p.sp-56+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save6 : Spills .linux p s t6.mem 6 := Spills.push g save5 (by decide) a5
    (show t5.regs.r15 = original s 5 from rfl)
  have ctx8 : t8.regs.rdi = p.ctx := e.ctx
  have ev0 : observe s ⟨.push .q (.reg .rbx), 1⟩ = ⟨plus p.entry 0,1,Operand.data .linuxX86 p 0 (.frame .write 48 8)⟩ := by
    simp only [observe,pc0,Operand.data];rw [a0] <;> rfl
  have ev1 : observe t1 ⟨.push .q (.reg .rbp), 1⟩ = ⟨plus p.entry 1,1,Operand.data .linuxX86 p 0 (.frame .write 40 8)⟩ := by
    simp only [observe,pc1,Operand.data];rw [a1] <;> rfl
  have ev2 : observe t2 ⟨.push .q (.reg .r12), 2⟩ = ⟨plus p.entry 2,2,Operand.data .linuxX86 p 0 (.frame .write 32 8)⟩ := by
    simp only [observe,pc2,Operand.data];rw [a2] <;> rfl
  have ev3 : observe t3 ⟨.push .q (.reg .r13), 2⟩ = ⟨plus p.entry 4,2,Operand.data .linuxX86 p 0 (.frame .write 24 8)⟩ := by
    simp only [observe,pc3,Operand.data];rw [a3] <;> rfl
  have ev4 : observe t4 ⟨.push .q (.reg .r14), 2⟩ = ⟨plus p.entry 6,2,Operand.data .linuxX86 p 0 (.frame .write 16 8)⟩ := by
    simp only [observe,pc4,Operand.data];rw [a4] <;> rfl
  have ev5 : observe t5 ⟨.push .q (.reg .r15), 2⟩ = ⟨plus p.entry 8,2,Operand.data .linuxX86 p 0 (.frame .write 8 8)⟩ := by
    simp only [observe,pc5,Operand.data];rw [a5] <;> rfl
  have ev6 : observe t6 ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ = ⟨plus p.entry 10,4,Operand.data .linuxX86 p 0 .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have ev7 : observe t7 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ = ⟨plus p.entry 14,3,Operand.data .linuxX86 p 0 .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩ = ⟨plus p.entry 17,3,Operand.data .linuxX86 p 0 (.count .read 4)⟩ := by
    simp [observe,pc8,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ctx8]
  have ev9 : observe t9 ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩ = ⟨plus p.entry 20,4,Operand.data .linuxX86 p 0 .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have ev10 : observe t10 ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩ = ⟨plus p.entry 24,2,Operand.data .linuxX86 p 0 .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have ev11 : observe t11 ⟨.jcc .e 22, 2⟩ = ⟨plus p.entry 26,2,Operand.data .linuxX86 p 0 .none⟩ := by
    simp only [observe,pc11,Operand.data]
  have cnt : t8.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 n :=
    (countSame g save6.frame).trans count
  have left : t11.regs.rbp = BitVec.ofNat 64 n := by
    change Value.trunc .d (t8.mem.readSize .d (t8.regs.rdi+8)) = _
    rw [ctx8, lowResult]
    change (half t8.mem (p.ctx+8)).zeroExtend 64 = _
    rw [← (halves _ _).1,cnt]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have test : (Cc.e.eval t11.flags) = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .d (Value.trunc .d t10.regs.rbp) t10.undefBit.1 t10.flags) = _
    rw [show t10.regs.rbp = BitVec.ofNat 64 n from left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have codeOK : canonical (plus p.entry 50) = true := by
    apply e.canonicalCode
    have hit := offset_in e.geometry.code
      (inside_offset e.geometry.code (d := 50) (w := 1) (by change _ ≤ (image .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  unfold plus at codeOK
  have taken : t11.rip+2+(22) = plus p.entry 50 := by
    rw [pc11];unfold plus <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have branch : op7416 t11 = {t11 with rip := dest .linux p n} := by
    unfold op7416
    rw [test,taken]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,Cpu.setRipChecked,Cpu.setRip,codeOK,pc11,plus,BitVec.add_assoc]
  refine ⟨t12,?_,?_⟩
  rotate_left
  ·
    unfold t12
    rw [branch]
    refine ⟨⟨⟨MemoryFrame.weaken save6.frame (fun _ h => .inl (.inl h)),
      MemoryFrame.weaken save6.frame (fun _ => Or.inl),save6.saved,e.live,?_,
      e.df,rfl,rfl,rfl⟩,rfl,e.ctx,?_,left⟩,
      wordsKeep g (by decide) (MemoryFrame.weaken save6.frame (fun _ => Or.inl))⟩
    · change s.regs.rsp-8-8-8-8-8-8-8 = p.sp-56
      rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    · change s.regs.rdi+16 = p.ctx+16
      rw [e.ctx]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ => Or.inl)) 0 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbx), 1⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op53_eq s e.live,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save1.frame (fun _ => Or.inl)) 1 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbp), 1⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op55_eq t1 e.live,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) 2 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r12), 2⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op4154_eq t2 e.live,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save3.frame (fun _ => Or.inl)) 4 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r13), 2⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op4155_eq t3 e.live,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save4.frame (fun _ => Or.inl)) 6 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r14), 2⟩ (by rfl) pc4 e.live ?_) ev4
  rw [op4156_eq t4 e.live,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save5.frame (fun _ => Or.inl)) 8 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r15), 2⟩ (by rfl) pc5 e.live ?_) ev5
  rw [op4157_eq t5 e.live,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 10 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (by rfl) pc6 e.live ?_) ev6
  rw [op4883ec08_eq t6 e.live,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 14 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ (by rfl) pc7 e.live ?_) ev7
  rw [op4989fc_eq t7 e.live,step7]
  refine congrStep (bodyStep (t := t8) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 17 3 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩ (by rfl) pc8 e.live ?_) ev8
  rw [op8b6f08_eq t8 e.live,step8]
  refine congrStep (bodyStep (t := t9) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 20 4 (by decide) (by decide) (by decide)
    ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩ (by rfl) pc9 e.live ?_) ev9
  rw [op488d5f10_eq t9 e.live,step9]
  refine congrStep (bodyStep (t := t10) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 24 2 (by decide) (by decide) (by decide)
    ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩ (by rfl) pc10 e.live ?_) ev10
  rw [op85ed_eq t10 e.live]
  refine congrStep (bodyStep (t := t11) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 26 2 (by decide) (by decide) (by decide)
    ⟨.jcc .e 22, 2⟩ (by rfl) pc11 e.live ?_) ev11
  rw [op7416_eq t11 e.live]
  exact .nil _

theorem setup_macos {l : Load .macosX86} (e : Loaded .macos l p s) (bound : n ≤ 4)
    (count : s.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 n) : Started .macos p s n := by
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
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t6.rip+4}
  have step6 : op4883ec08 t6 = t7 := rfl
  have pc6 : t6.rip = plus p.entry 10 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8, r12 := s.regs.rdi},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t7.rip+3}
  have step7 : op4989fc t7 = t8 := rfl
  have pc7 : t7.rip = plus p.entry 14 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8, r12 := s.regs.rdi, rbp := Value.trunc .d (t6.mem.readSize .d (s.regs.rdi+8))},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t8.rip+3}
  have step8 : op8b6f08 t8 = t9 := rfl
  have pc8 : t8.rip = plus p.entry 17 := by
    change t7.rip+3 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-8, r12 := s.regs.rdi, rbp := Value.trunc .d (t6.mem.readSize .d (s.regs.rdi+8)), rbx := s.regs.rdi+16},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 8 s.flags,
      rip := t9.rip+4}
  have step9 : op488d5f10 t9 = t10 := rfl
  have pc9 : t9.rip = plus p.entry 20 := by
    change t8.rip+3 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := op85ed t10
  have pc10 : t10.rip = plus p.entry 24 := by
    change t9.rip+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  let t12 := op7413 t11
  have pc11 : t11.rip = plus p.entry 26 := by
    change t10.rip+2 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have a0 : s.regs.rsp-8 = cell .macos p 0 := by
    change s.regs.rsp-8 = p.sp-56+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save1 : Spills .macos p s t1.mem 1 := Spills.push g save0 (by decide) a0
    (show s.regs.rbx = original s 0 from rfl)
  have a1 : t1.regs.rsp-8 = cell .macos p 1 := by
    change s.regs.rsp-8-8 = p.sp-56+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save2 : Spills .macos p s t2.mem 2 := Spills.push g save1 (by decide) a1
    (show t1.regs.rbp = original s 1 from rfl)
  have a2 : t2.regs.rsp-8 = cell .macos p 2 := by
    change s.regs.rsp-8-8-8 = p.sp-56+32
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save3 : Spills .macos p s t3.mem 3 := Spills.push g save2 (by decide) a2
    (show t2.regs.r12 = original s 2 from rfl)
  have a3 : t3.regs.rsp-8 = cell .macos p 3 := by
    change s.regs.rsp-8-8-8-8 = p.sp-56+24
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save4 : Spills .macos p s t4.mem 4 := Spills.push g save3 (by decide) a3
    (show t3.regs.r13 = original s 3 from rfl)
  have a4 : t4.regs.rsp-8 = cell .macos p 4 := by
    change s.regs.rsp-8-8-8-8-8 = p.sp-56+16
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save5 : Spills .macos p s t5.mem 5 := Spills.push g save4 (by decide) a4
    (show t4.regs.r14 = original s 4 from rfl)
  have a5 : t5.regs.rsp-8 = cell .macos p 5 := by
    change s.regs.rsp-8-8-8-8-8-8 = p.sp-56+8
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save6 : Spills .macos p s t6.mem 6 := Spills.push g save5 (by decide) a5
    (show t5.regs.r15 = original s 5 from rfl)
  have ctx8 : t8.regs.rdi = p.ctx := e.ctx
  have ev0 : observe s ⟨.push .q (.reg .rbx), 1⟩ = ⟨plus p.entry 0,1,Operand.data .macosX86 p 0 (.frame .write 48 8)⟩ := by
    simp only [observe,pc0,Operand.data];rw [a0] <;> rfl
  have ev1 : observe t1 ⟨.push .q (.reg .rbp), 1⟩ = ⟨plus p.entry 1,1,Operand.data .macosX86 p 0 (.frame .write 40 8)⟩ := by
    simp only [observe,pc1,Operand.data];rw [a1] <;> rfl
  have ev2 : observe t2 ⟨.push .q (.reg .r12), 2⟩ = ⟨plus p.entry 2,2,Operand.data .macosX86 p 0 (.frame .write 32 8)⟩ := by
    simp only [observe,pc2,Operand.data];rw [a2] <;> rfl
  have ev3 : observe t3 ⟨.push .q (.reg .r13), 2⟩ = ⟨plus p.entry 4,2,Operand.data .macosX86 p 0 (.frame .write 24 8)⟩ := by
    simp only [observe,pc3,Operand.data];rw [a3] <;> rfl
  have ev4 : observe t4 ⟨.push .q (.reg .r14), 2⟩ = ⟨plus p.entry 6,2,Operand.data .macosX86 p 0 (.frame .write 16 8)⟩ := by
    simp only [observe,pc4,Operand.data];rw [a4] <;> rfl
  have ev5 : observe t5 ⟨.push .q (.reg .r15), 2⟩ = ⟨plus p.entry 8,2,Operand.data .macosX86 p 0 (.frame .write 8 8)⟩ := by
    simp only [observe,pc5,Operand.data];rw [a5] <;> rfl
  have ev6 : observe t6 ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ = ⟨plus p.entry 10,4,Operand.data .macosX86 p 0 .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have ev7 : observe t7 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ = ⟨plus p.entry 14,3,Operand.data .macosX86 p 0 .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩ = ⟨plus p.entry 17,3,Operand.data .macosX86 p 0 (.count .read 4)⟩ := by
    simp [observe,pc8,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ctx8]
  have ev9 : observe t9 ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩ = ⟨plus p.entry 20,4,Operand.data .macosX86 p 0 .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have ev10 : observe t10 ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩ = ⟨plus p.entry 24,2,Operand.data .macosX86 p 0 .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have ev11 : observe t11 ⟨.jcc .e 19, 2⟩ = ⟨plus p.entry 26,2,Operand.data .macosX86 p 0 .none⟩ := by
    simp only [observe,pc11,Operand.data]
  have cnt : t8.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 n :=
    (countSame g save6.frame).trans count
  have left : t11.regs.rbp = BitVec.ofNat 64 n := by
    change Value.trunc .d (t8.mem.readSize .d (t8.regs.rdi+8)) = _
    rw [ctx8, lowResult]
    change (half t8.mem (p.ctx+8)).zeroExtend 64 = _
    rw [← (halves _ _).1,cnt]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have test : (Cc.e.eval t11.flags) = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .d (Value.trunc .d t10.regs.rbp) t10.undefBit.1 t10.flags) = _
    rw [show t10.regs.rbp = BitVec.ofNat 64 n from left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have codeOK : canonical (plus p.entry 47) = true := by
    apply e.canonicalCode
    have hit := offset_in e.geometry.code
      (inside_offset e.geometry.code (d := 47) (w := 1) (by change _ ≤ (image .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  unfold plus at codeOK
  have taken : t11.rip+2+(19) = plus p.entry 47 := by
    rw [pc11];unfold plus <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have branch : op7413 t11 = {t11 with rip := dest .macos p n} := by
    unfold op7413
    rw [test,taken]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,Cpu.setRipChecked,Cpu.setRip,codeOK,pc11,plus,BitVec.add_assoc]
  refine ⟨t12,?_,?_⟩
  rotate_left
  ·
    unfold t12
    rw [branch]
    refine ⟨⟨⟨MemoryFrame.weaken save6.frame (fun _ h => .inl (.inl h)),
      MemoryFrame.weaken save6.frame (fun _ => Or.inl),save6.saved,e.live,?_,
      e.df,rfl,rfl,rfl⟩,rfl,e.ctx,?_,left⟩,
      wordsKeep g (by decide) (MemoryFrame.weaken save6.frame (fun _ => Or.inl))⟩
    · change s.regs.rsp-8-8-8-8-8-8-8 = p.sp-56
      rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    · change s.regs.rdi+16 = p.ctx+16
      rw [e.ctx]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ => Or.inl)) 0 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbx), 1⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op53_eq s e.live,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save1.frame (fun _ => Or.inl)) 1 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbp), 1⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op55_eq t1 e.live,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) 2 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r12), 2⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op4154_eq t2 e.live,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save3.frame (fun _ => Or.inl)) 4 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r13), 2⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op4155_eq t3 e.live,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save4.frame (fun _ => Or.inl)) 6 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r14), 2⟩ (by rfl) pc4 e.live ?_) ev4
  rw [op4156_eq t4 e.live,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save5.frame (fun _ => Or.inl)) 8 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r15), 2⟩ (by rfl) pc5 e.live ?_) ev5
  rw [op4157_eq t5 e.live,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 10 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (by rfl) pc6 e.live ?_) ev6
  rw [op4883ec08_eq t6 e.live,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 14 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ (by rfl) pc7 e.live ?_) ev7
  rw [op4989fc_eq t7 e.live,step7]
  refine congrStep (bodyStep (t := t8) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 17 3 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩ (by rfl) pc8 e.live ?_) ev8
  rw [op8b6f08_eq t8 e.live,step8]
  refine congrStep (bodyStep (t := t9) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 20 4 (by decide) (by decide) (by decide)
    ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩ (by rfl) pc9 e.live ?_) ev9
  rw [op488d5f10_eq t9 e.live,step9]
  refine congrStep (bodyStep (t := t10) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 24 2 (by decide) (by decide) (by decide)
    ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩ (by rfl) pc10 e.live ?_) ev10
  rw [op85ed_eq t10 e.live]
  refine congrStep (bodyStep (t := t11) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 26 2 (by decide) (by decide) (by decide)
    ⟨.jcc .e 19, 2⟩ (by rfl) pc11 e.live ?_) ev11
  rw [op7413_eq t11 e.live]
  exact .nil _

theorem setup_windows {l : Load .windowsX86} (e : Loaded .windows l p s) (bound : n ≤ 4)
    (count : s.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 n) : Started .windows p s n := by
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
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t6.rip+4}
  have step6 : op4883ec28 t6 = t7 := rfl
  have pc6 : t6.rip = plus p.entry 10 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40, r12 := s.regs.rdi},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t7.rip+3}
  have step7 : op4989fc t7 = t8 := rfl
  have pc7 : t7.rip = plus p.entry 14 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40, r12 := s.regs.rdi, rbp := Value.trunc .d (t6.mem.readSize .d (s.regs.rdi+8))},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t8.rip+3}
  have step8 : op8b6f08 t8 = t9 := rfl
  have pc8 : t8.rip = plus p.entry 17 := by
    change t7.rip+3 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 : Cpu := {s with
      regs := {s.regs with rsp := s.regs.rsp-8-8-8-8-8-8-40, r12 := s.regs.rdi, rbp := Value.trunc .d (t6.mem.readSize .d (s.regs.rdi+8)), rbx := s.regs.rdi+16},
      mem := t6.mem,
      flags := Flags.sub .q t6.regs.rsp 40 s.flags,
      rip := t9.rip+4}
  have step9 : op488d5f10 t9 = t10 := rfl
  have pc9 : t9.rip = plus p.entry 20 := by
    change t8.rip+3 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  let t11 := op85ed t10
  have pc10 : t10.rip = plus p.entry 24 := by
    change t9.rip+4 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  let t12 := op741b t11
  have pc11 : t11.rip = plus p.entry 26 := by
    change t10.rip+2 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have a0 : s.regs.rsp-8 = cell .windows p 0 := by
    change s.regs.rsp-8 = p.sp-88+80
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save1 : Spills .windows p s t1.mem 1 := Spills.push g save0 (by decide) a0
    (show s.regs.rbx = original s 0 from rfl)
  have a1 : t1.regs.rsp-8 = cell .windows p 1 := by
    change s.regs.rsp-8-8 = p.sp-88+72
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save2 : Spills .windows p s t2.mem 2 := Spills.push g save1 (by decide) a1
    (show t1.regs.rbp = original s 1 from rfl)
  have a2 : t2.regs.rsp-8 = cell .windows p 2 := by
    change s.regs.rsp-8-8-8 = p.sp-88+64
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save3 : Spills .windows p s t3.mem 3 := Spills.push g save2 (by decide) a2
    (show t2.regs.r12 = original s 2 from rfl)
  have a3 : t3.regs.rsp-8 = cell .windows p 3 := by
    change s.regs.rsp-8-8-8-8 = p.sp-88+56
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save4 : Spills .windows p s t4.mem 4 := Spills.push g save3 (by decide) a3
    (show t3.regs.r13 = original s 3 from rfl)
  have a4 : t4.regs.rsp-8 = cell .windows p 4 := by
    change s.regs.rsp-8-8-8-8-8 = p.sp-88+48
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save5 : Spills .windows p s t5.mem 5 := Spills.push g save4 (by decide) a4
    (show t4.regs.r14 = original s 4 from rfl)
  have a5 : t5.regs.rsp-8 = cell .windows p 5 := by
    change s.regs.rsp-8-8-8-8-8-8 = p.sp-88+40
    rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have save6 : Spills .windows p s t6.mem 6 := Spills.push g save5 (by decide) a5
    (show t5.regs.r15 = original s 5 from rfl)
  have ctx8 : t8.regs.rdi = p.ctx := e.ctx
  have ev0 : observe s ⟨.push .q (.reg .rbx), 1⟩ = ⟨plus p.entry 0,1,Operand.data .windowsX86 p 0 (.frame .write 80 8)⟩ := by
    simp only [observe,pc0,Operand.data];rw [a0] <;> rfl
  have ev1 : observe t1 ⟨.push .q (.reg .rbp), 1⟩ = ⟨plus p.entry 1,1,Operand.data .windowsX86 p 0 (.frame .write 72 8)⟩ := by
    simp only [observe,pc1,Operand.data];rw [a1] <;> rfl
  have ev2 : observe t2 ⟨.push .q (.reg .r12), 2⟩ = ⟨plus p.entry 2,2,Operand.data .windowsX86 p 0 (.frame .write 64 8)⟩ := by
    simp only [observe,pc2,Operand.data];rw [a2] <;> rfl
  have ev3 : observe t3 ⟨.push .q (.reg .r13), 2⟩ = ⟨plus p.entry 4,2,Operand.data .windowsX86 p 0 (.frame .write 56 8)⟩ := by
    simp only [observe,pc3,Operand.data];rw [a3] <;> rfl
  have ev4 : observe t4 ⟨.push .q (.reg .r14), 2⟩ = ⟨plus p.entry 6,2,Operand.data .windowsX86 p 0 (.frame .write 48 8)⟩ := by
    simp only [observe,pc4,Operand.data];rw [a4] <;> rfl
  have ev5 : observe t5 ⟨.push .q (.reg .r15), 2⟩ = ⟨plus p.entry 8,2,Operand.data .windowsX86 p 0 (.frame .write 40 8)⟩ := by
    simp only [observe,pc5,Operand.data];rw [a5] <;> rfl
  have ev6 : observe t6 ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ = ⟨plus p.entry 10,4,Operand.data .windowsX86 p 0 .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have ev7 : observe t7 ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ = ⟨plus p.entry 14,3,Operand.data .windowsX86 p 0 .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩ = ⟨plus p.entry 17,3,Operand.data .windowsX86 p 0 (.count .read 4)⟩ := by
    simp [observe,pc8,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ctx8]
  have ev9 : observe t9 ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩ = ⟨plus p.entry 20,4,Operand.data .windowsX86 p 0 .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have ev10 : observe t10 ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩ = ⟨plus p.entry 24,2,Operand.data .windowsX86 p 0 .none⟩ := by
    simp only [observe,pc10,Operand.data]
  have ev11 : observe t11 ⟨.jcc .e 27, 2⟩ = ⟨plus p.entry 26,2,Operand.data .windowsX86 p 0 .none⟩ := by
    simp only [observe,pc11,Operand.data]
  have cnt : t8.mem.readSize .q (p.ctx+8) = BitVec.ofNat 64 n :=
    (countSame g save6.frame).trans count
  have left : t11.regs.rbp = BitVec.ofNat 64 n := by
    change Value.trunc .d (t8.mem.readSize .d (t8.regs.rdi+8)) = _
    rw [ctx8, lowResult]
    change (half t8.mem (p.ctx+8)).zeroExtend 64 = _
    rw [← (halves _ _).1,cnt]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have test : (Cc.e.eval t11.flags) = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .d (Value.trunc .d t10.regs.rbp) t10.undefBit.1 t10.flags) = _
    rw [show t10.regs.rbp = BitVec.ofNat 64 n from left]
    have vals : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases vals with rfl|rfl|rfl|rfl|rfl <;> rfl
  have codeOK : canonical (plus p.entry 55) = true := by
    apply e.canonicalCode
    have hit := offset_in e.geometry.code
      (inside_offset e.geometry.code (d := 55) (w := 1) (by change _ ≤ (image .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  unfold plus at codeOK
  have taken : t11.rip+2+(27) = plus p.entry 55 := by
    rw [pc11];unfold plus <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have branch : op741b t11 = {t11 with rip := dest .windows p n} := by
    unfold op741b
    rw [test,taken]
    by_cases zero : n = 0 <;>
      simp [zero,dest,afterLoop,Cpu.setRipChecked,Cpu.setRip,codeOK,pc11,plus,BitVec.add_assoc]
  refine ⟨t12,?_,?_⟩
  rotate_left
  ·
    unfold t12
    rw [branch]
    refine ⟨⟨⟨MemoryFrame.weaken save6.frame (fun _ h => .inl (.inl h)),
      MemoryFrame.weaken save6.frame (fun _ => Or.inl),save6.saved,e.live,?_,
      e.df,rfl,rfl,rfl⟩,rfl,e.ctx,?_,left⟩,
      wordsKeep g (by decide) (MemoryFrame.weaken save6.frame (fun _ => Or.inl))⟩
    · change s.regs.rsp-8-8-8-8-8-8-40 = p.sp-88
      rw [e.sp] <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    · change s.regs.rdi+16 = p.ctx+16
      rw [e.ctx]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.weaken save0.frame (fun _ => Or.inl)) 0 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbx), 1⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op53_eq s e.live,step0]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.weaken save1.frame (fun _ => Or.inl)) 1 1 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .rbp), 1⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op55_eq t1 e.live,step1]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.weaken save2.frame (fun _ => Or.inl)) 2 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r12), 2⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op4154_eq t2 e.live,step2]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.weaken save3.frame (fun _ => Or.inl)) 4 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r13), 2⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op4155_eq t3 e.live,step3]
  refine congrStep (bodyStep (t := t4) e (MemoryFrame.weaken save4.frame (fun _ => Or.inl)) 6 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r14), 2⟩ (by rfl) pc4 e.live ?_) ev4
  rw [op4156_eq t4 e.live,step4]
  refine congrStep (bodyStep (t := t5) e (MemoryFrame.weaken save5.frame (fun _ => Or.inl)) 8 2 (by decide) (by decide) (by decide)
    ⟨.push .q (.reg .r15), 2⟩ (by rfl) pc5 e.live ?_) ev5
  rw [op4157_eq t5 e.live,step5]
  refine congrStep (bodyStep (t := t6) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 10 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (by rfl) pc6 e.live ?_) ev6
  rw [op4883ec28_eq t6 e.live,step6]
  refine congrStep (bodyStep (t := t7) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 14 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ (by rfl) pc7 e.live ?_) ev7
  rw [op4989fc_eq t7 e.live,step7]
  refine congrStep (bodyStep (t := t8) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 17 3 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rbp) (.mem {base := some .rdi, disp := 8}), 3⟩ (by rfl) pc8 e.live ?_) ev8
  rw [op8b6f08_eq t8 e.live,step8]
  refine congrStep (bodyStep (t := t9) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 20 4 (by decide) (by decide) (by decide)
    ⟨.lea .q .rbx {base := some .rdi, disp := 16}, 4⟩ (by rfl) pc9 e.live ?_) ev9
  rw [op488d5f10_eq t9 e.live,step9]
  refine congrStep (bodyStep (t := t10) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 24 2 (by decide) (by decide) (by decide)
    ⟨.bin .test .d (.reg .rbp) (.reg .rbp), 2⟩ (by rfl) pc10 e.live ?_) ev10
  rw [op85ed_eq t10 e.live]
  refine congrStep (bodyStep (t := t11) e (MemoryFrame.weaken save6.frame (fun _ => Or.inl)) 26 2 (by decide) (by decide) (by decide)
    ⟨.jcc .e 27, 2⟩ (by rfl) pc11 e.live ?_) ev11
  rw [op741b_eq t11 e.live]
  exact .nil _


end Quic.ShellClose.X86_64
