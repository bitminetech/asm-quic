import Proofs.QuicShellClockX86Head

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem savedReturn (e : Loaded .clock os l p s) (fr : Frame os p s.mem t.mem) :
    t.mem.readSize .q p.sp = p.ret := by
  have room : inside (p.saved (profile os)) p.sp 8 := by
    cases os <;> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine (MemoryFrame.read64 fr _ ?_).trans e.ret
  intro _ hi hit
  have out := e.geometry.protectedReturn _ (offset_in e.geometry.high room hi)
  exact hit.elim out.1 out.2.1

theorem finish_linux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (stable : Stable .linux p s u) (atExit : u.rip = plus p.entry 155) :
    ∃ t, Segment (engine .linux p) p.ret u ((Clock.restorePlan p .linuxX86).drop 0) t ∧
      t.rip = p.ret ∧ ABI s t ∧ t.regs.rax = u.regs.rax ∧
      t.mem = u.mem := by
  have g := e.geometry
  have sp : u.regs.rsp = p.sp-72 := stable.sp
  have pc0 : u.rip = plus p.entry 155 := atExit
  let t1 := op4883c418 u
  have ev0 : observe u ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ = ⟨plus p.entry 155,4,Operand.data .clock .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.rip = plus p.entry 159 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have sp1 : t1.regs.rsp = p.sp-72+24 := by
    change u.regs.rsp+24 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore5 : t1.mem.readSize .q t1.regs.rsp = s.regs.r15 := by
    rw [sp1];exact stable.stored 5 (by decide)
  let t2 : Cpu := {t1 with regs := {t1.regs with rsp := t1.regs.rsp+8, r15 := s.regs.r15}, rip := t1.rip+2}
  have step1 : op415f t1 = t2 := by
    rw [op415f,restore5] <;> rfl
  have ev1 : observe t1 ⟨.pop .q (.reg .r15), 2⟩ = ⟨plus p.entry 159,2,Operand.data .clock .linuxX86 p (.frame .read 24 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp1,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc2 : t2.rip = plus p.entry 161 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.regs.rsp = p.sp-72+32 := by
    change u.regs.rsp+24+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore4 : t2.mem.readSize .q t2.regs.rsp = s.regs.r14 := by
    rw [sp2];exact stable.stored 4 (by decide)
  let t3 : Cpu := {t1 with regs := {t1.regs with rsp := t2.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14}, rip := t2.rip+2}
  have step2 : op415e t2 = t3 := by
    rw [op415e,restore4] <;> rfl
  have ev2 : observe t2 ⟨.pop .q (.reg .r14), 2⟩ = ⟨plus p.entry 161,2,Operand.data .clock .linuxX86 p (.frame .read 32 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp2,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc3 : t3.rip = plus p.entry 163 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.regs.rsp = p.sp-72+40 := by
    change u.regs.rsp+24+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore3 : t3.mem.readSize .q t3.regs.rsp = s.regs.r13 := by
    rw [sp3];exact stable.stored 3 (by decide)
  let t4 : Cpu := {t1 with regs := {t1.regs with rsp := t3.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13}, rip := t3.rip+2}
  have step3 : op415d t3 = t4 := by
    rw [op415d,restore3] <;> rfl
  have ev3 : observe t3 ⟨.pop .q (.reg .r13), 2⟩ = ⟨plus p.entry 163,2,Operand.data .clock .linuxX86 p (.frame .read 40 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp3,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc4 : t4.rip = plus p.entry 165 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.regs.rsp = p.sp-72+48 := by
    change u.regs.rsp+24+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore2 : t4.mem.readSize .q t4.regs.rsp = s.regs.r12 := by
    rw [sp4];exact stable.stored 2 (by decide)
  let t5 : Cpu := {t1 with regs := {t1.regs with rsp := t4.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12}, rip := t4.rip+2}
  have step4 : op415c t4 = t5 := by
    rw [op415c,restore2] <;> rfl
  have ev4 : observe t4 ⟨.pop .q (.reg .r12), 2⟩ = ⟨plus p.entry 165,2,Operand.data .clock .linuxX86 p (.frame .read 48 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp4,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc5 : t5.rip = plus p.entry 167 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.regs.rsp = p.sp-72+56 := by
    change u.regs.rsp+24+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore1 : t5.mem.readSize .q t5.regs.rsp = s.regs.rbp := by
    rw [sp5];exact stable.stored 1 (by decide)
  let t6 : Cpu := {t1 with regs := {t1.regs with rsp := t5.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp}, rip := t5.rip+1}
  have step5 : op5d t5 = t6 := by
    rw [op5d,restore1] <;> rfl
  have ev5 : observe t5 ⟨.pop .q (.reg .rbp), 1⟩ = ⟨plus p.entry 167,1,Operand.data .clock .linuxX86 p (.frame .read 56 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp5,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc6 : t6.rip = plus p.entry 168 := by
    change t5.rip+1 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.regs.rsp = p.sp-72+64 := by
    change u.regs.rsp+24+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore0 : t6.mem.readSize .q t6.regs.rsp = s.regs.rbx := by
    rw [sp6];exact stable.stored 0 (by decide)
  let t7 : Cpu := {t1 with regs := {t1.regs with rsp := t6.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := t6.rip+1}
  have step6 : op5b t6 = t7 := by
    rw [op5b,restore0] <;> rfl
  have ev6 : observe t6 ⟨.pop .q (.reg .rbx), 1⟩ = ⟨plus p.entry 168,1,Operand.data .clock .linuxX86 p (.frame .read 64 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp6,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc7 : t7.rip = plus p.entry 169 := by
    change t6.rip+1 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have exitSP : t7.regs.rsp = p.sp := by
    change u.regs.rsp+24+8+8+8+8+8+8 = _
    rw [sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have back : t7.mem.readSize .q t7.regs.rsp = p.ret := by
    rw [exitSP];exact savedReturn (t := u) e stable.broad
  have canReturn : canonical (t7.mem.readSize .q t7.regs.rsp) = true := by
    rw [back];exact e.canonicalReturn
  let t8 : Cpu := {t1 with regs := {t1.regs with rsp := t7.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := p.ret}
  have step7 : opc3 t7 = t8 := by
    rw [opc3,back] <;> rfl
  have ev7 : observe t7 ⟨.ret, 1⟩ = ⟨plus p.entry 169,1,Operand.data .clock .linuxX86 p .popReturn⟩ := by
    simp [observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,exitSP]
  refine ⟨t8,?_,?_⟩
  rotate_left
  · have top : t8.regs.rsp = s.regs.rsp+8 := by
      change t7.regs.rsp+8 = _
      rw [exitSP,e.sp]
    have back : t8.rip = s.mem.readSize .q s.regs.rsp := by
      change p.ret = _
      rw [e.sp,e.ret]
    have keep : CoreKeep s t8 :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,stable.df,stable.fs,stable.gs,stable.csr⟩
    exact ⟨rfl,⟨stable.live,back,top,keep⟩,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e stable.broad 155 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ (by rfl) pc0 stable.live ?_) ev0
  rw [op4883c418_eq u stable.live]
  refine congrStep (bodyStep (t := t1) e stable.broad 159 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r15), 2⟩ (by rfl) pc1 stable.live ?_) ev1
  rw [op415f_eq t1 stable.live,step1]
  refine congrStep (bodyStep (t := t2) e stable.broad 161 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r14), 2⟩ (by rfl) pc2 stable.live ?_) ev2
  rw [op415e_eq t2 stable.live,step2]
  refine congrStep (bodyStep (t := t3) e stable.broad 163 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r13), 2⟩ (by rfl) pc3 stable.live ?_) ev3
  rw [op415d_eq t3 stable.live,step3]
  refine congrStep (bodyStep (t := t4) e stable.broad 165 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r12), 2⟩ (by rfl) pc4 stable.live ?_) ev4
  rw [op415c_eq t4 stable.live,step4]
  refine congrStep (bodyStep (t := t5) e stable.broad 167 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbp), 1⟩ (by rfl) pc5 stable.live ?_) ev5
  rw [op5d_eq t5 stable.live,step5]
  refine congrStep (bodyStep (t := t6) e stable.broad 168 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbx), 1⟩ (by rfl) pc6 stable.live ?_) ev6
  rw [op5b_eq t6 stable.live,step6]
  refine congrStep (bodyStep (t := t7) e stable.broad 169 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc7 stable.live ?_) ev7
  rw [opc3_eq t7 stable.live canReturn,step7]
  exact .nil _

theorem finish_macos {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (stable : Stable .macos p s u) (atExit : u.rip = plus p.entry 104) :
    ∃ t, Segment (engine .macos p) p.ret u ((Clock.restorePlan p .macosX86).drop 0) t ∧
      t.rip = p.ret ∧ ABI s t ∧ t.regs.rax = u.regs.rax ∧
      t.mem = u.mem := by
  have g := e.geometry
  have sp : u.regs.rsp = p.sp-56 := stable.sp
  have pc0 : u.rip = plus p.entry 104 := atExit
  let t1 := op4883c408 u
  have ev0 : observe u ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ = ⟨plus p.entry 104,4,Operand.data .clock .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.rip = plus p.entry 108 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have sp1 : t1.regs.rsp = p.sp-56+8 := by
    change u.regs.rsp+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore5 : t1.mem.readSize .q t1.regs.rsp = s.regs.r15 := by
    rw [sp1];exact stable.stored 5 (by decide)
  let t2 : Cpu := {t1 with regs := {t1.regs with rsp := t1.regs.rsp+8, r15 := s.regs.r15}, rip := t1.rip+2}
  have step1 : op415f t1 = t2 := by
    rw [op415f,restore5] <;> rfl
  have ev1 : observe t1 ⟨.pop .q (.reg .r15), 2⟩ = ⟨plus p.entry 108,2,Operand.data .clock .macosX86 p (.frame .read 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp1,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc2 : t2.rip = plus p.entry 110 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.regs.rsp = p.sp-56+16 := by
    change u.regs.rsp+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore4 : t2.mem.readSize .q t2.regs.rsp = s.regs.r14 := by
    rw [sp2];exact stable.stored 4 (by decide)
  let t3 : Cpu := {t1 with regs := {t1.regs with rsp := t2.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14}, rip := t2.rip+2}
  have step2 : op415e t2 = t3 := by
    rw [op415e,restore4] <;> rfl
  have ev2 : observe t2 ⟨.pop .q (.reg .r14), 2⟩ = ⟨plus p.entry 110,2,Operand.data .clock .macosX86 p (.frame .read 16 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp2,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc3 : t3.rip = plus p.entry 112 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.regs.rsp = p.sp-56+24 := by
    change u.regs.rsp+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore3 : t3.mem.readSize .q t3.regs.rsp = s.regs.r13 := by
    rw [sp3];exact stable.stored 3 (by decide)
  let t4 : Cpu := {t1 with regs := {t1.regs with rsp := t3.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13}, rip := t3.rip+2}
  have step3 : op415d t3 = t4 := by
    rw [op415d,restore3] <;> rfl
  have ev3 : observe t3 ⟨.pop .q (.reg .r13), 2⟩ = ⟨plus p.entry 112,2,Operand.data .clock .macosX86 p (.frame .read 24 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp3,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc4 : t4.rip = plus p.entry 114 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.regs.rsp = p.sp-56+32 := by
    change u.regs.rsp+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore2 : t4.mem.readSize .q t4.regs.rsp = s.regs.r12 := by
    rw [sp4];exact stable.stored 2 (by decide)
  let t5 : Cpu := {t1 with regs := {t1.regs with rsp := t4.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12}, rip := t4.rip+2}
  have step4 : op415c t4 = t5 := by
    rw [op415c,restore2] <;> rfl
  have ev4 : observe t4 ⟨.pop .q (.reg .r12), 2⟩ = ⟨plus p.entry 114,2,Operand.data .clock .macosX86 p (.frame .read 32 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp4,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc5 : t5.rip = plus p.entry 116 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.regs.rsp = p.sp-56+40 := by
    change u.regs.rsp+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore1 : t5.mem.readSize .q t5.regs.rsp = s.regs.rbp := by
    rw [sp5];exact stable.stored 1 (by decide)
  let t6 : Cpu := {t1 with regs := {t1.regs with rsp := t5.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp}, rip := t5.rip+1}
  have step5 : op5d t5 = t6 := by
    rw [op5d,restore1] <;> rfl
  have ev5 : observe t5 ⟨.pop .q (.reg .rbp), 1⟩ = ⟨plus p.entry 116,1,Operand.data .clock .macosX86 p (.frame .read 40 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp5,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc6 : t6.rip = plus p.entry 117 := by
    change t5.rip+1 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.regs.rsp = p.sp-56+48 := by
    change u.regs.rsp+8+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore0 : t6.mem.readSize .q t6.regs.rsp = s.regs.rbx := by
    rw [sp6];exact stable.stored 0 (by decide)
  let t7 : Cpu := {t1 with regs := {t1.regs with rsp := t6.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := t6.rip+1}
  have step6 : op5b t6 = t7 := by
    rw [op5b,restore0] <;> rfl
  have ev6 : observe t6 ⟨.pop .q (.reg .rbx), 1⟩ = ⟨plus p.entry 117,1,Operand.data .clock .macosX86 p (.frame .read 48 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp6,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc7 : t7.rip = plus p.entry 118 := by
    change t6.rip+1 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have exitSP : t7.regs.rsp = p.sp := by
    change u.regs.rsp+8+8+8+8+8+8+8 = _
    rw [sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have back : t7.mem.readSize .q t7.regs.rsp = p.ret := by
    rw [exitSP];exact savedReturn (t := u) e stable.broad
  have canReturn : canonical (t7.mem.readSize .q t7.regs.rsp) = true := by
    rw [back];exact e.canonicalReturn
  let t8 : Cpu := {t1 with regs := {t1.regs with rsp := t7.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := p.ret}
  have step7 : opc3 t7 = t8 := by
    rw [opc3,back] <;> rfl
  have ev7 : observe t7 ⟨.ret, 1⟩ = ⟨plus p.entry 118,1,Operand.data .clock .macosX86 p .popReturn⟩ := by
    simp [observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,exitSP]
  refine ⟨t8,?_,?_⟩
  rotate_left
  · have top : t8.regs.rsp = s.regs.rsp+8 := by
      change t7.regs.rsp+8 = _
      rw [exitSP,e.sp]
    have back : t8.rip = s.mem.readSize .q s.regs.rsp := by
      change p.ret = _
      rw [e.sp,e.ret]
    have keep : CoreKeep s t8 :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,stable.df,stable.fs,stable.gs,stable.csr⟩
    exact ⟨rfl,⟨stable.live,back,top,keep⟩,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e stable.broad 104 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ (by rfl) pc0 stable.live ?_) ev0
  rw [op4883c408_eq u stable.live]
  refine congrStep (bodyStep (t := t1) e stable.broad 108 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r15), 2⟩ (by rfl) pc1 stable.live ?_) ev1
  rw [op415f_eq t1 stable.live,step1]
  refine congrStep (bodyStep (t := t2) e stable.broad 110 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r14), 2⟩ (by rfl) pc2 stable.live ?_) ev2
  rw [op415e_eq t2 stable.live,step2]
  refine congrStep (bodyStep (t := t3) e stable.broad 112 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r13), 2⟩ (by rfl) pc3 stable.live ?_) ev3
  rw [op415d_eq t3 stable.live,step3]
  refine congrStep (bodyStep (t := t4) e stable.broad 114 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r12), 2⟩ (by rfl) pc4 stable.live ?_) ev4
  rw [op415c_eq t4 stable.live,step4]
  refine congrStep (bodyStep (t := t5) e stable.broad 116 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbp), 1⟩ (by rfl) pc5 stable.live ?_) ev5
  rw [op5d_eq t5 stable.live,step5]
  refine congrStep (bodyStep (t := t6) e stable.broad 117 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbx), 1⟩ (by rfl) pc6 stable.live ?_) ev6
  rw [op5b_eq t6 stable.live,step6]
  refine congrStep (bodyStep (t := t7) e stable.broad 118 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc7 stable.live ?_) ev7
  rw [opc3_eq t7 stable.live canReturn,step7]
  exact .nil _

theorem finish_windows {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (stable : Stable .windows p s u) (atExit : u.rip = plus p.entry 106) :
    ∃ t, Segment (engine .windows p) p.ret u ((Clock.restorePlan p .windowsX86).drop 0) t ∧
      t.rip = p.ret ∧ ABI s t ∧ t.regs.rax = u.regs.rax ∧
      t.mem = u.mem := by
  have g := e.geometry
  have sp : u.regs.rsp = p.sp-88 := stable.sp
  have pc0 : u.rip = plus p.entry 106 := atExit
  let t1 := op4883c428 u
  have ev0 : observe u ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ = ⟨plus p.entry 106,4,Operand.data .clock .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.rip = plus p.entry 110 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have sp1 : t1.regs.rsp = p.sp-88+40 := by
    change u.regs.rsp+40 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore5 : t1.mem.readSize .q t1.regs.rsp = s.regs.r15 := by
    rw [sp1];exact stable.stored 5 (by decide)
  let t2 : Cpu := {t1 with regs := {t1.regs with rsp := t1.regs.rsp+8, r15 := s.regs.r15}, rip := t1.rip+2}
  have step1 : op415f t1 = t2 := by
    rw [op415f,restore5] <;> rfl
  have ev1 : observe t1 ⟨.pop .q (.reg .r15), 2⟩ = ⟨plus p.entry 110,2,Operand.data .clock .windowsX86 p (.frame .read 40 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp1,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc2 : t2.rip = plus p.entry 112 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have sp2 : t2.regs.rsp = p.sp-88+48 := by
    change u.regs.rsp+40+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore4 : t2.mem.readSize .q t2.regs.rsp = s.regs.r14 := by
    rw [sp2];exact stable.stored 4 (by decide)
  let t3 : Cpu := {t1 with regs := {t1.regs with rsp := t2.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14}, rip := t2.rip+2}
  have step2 : op415e t2 = t3 := by
    rw [op415e,restore4] <;> rfl
  have ev2 : observe t2 ⟨.pop .q (.reg .r14), 2⟩ = ⟨plus p.entry 112,2,Operand.data .clock .windowsX86 p (.frame .read 48 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp2,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc3 : t3.rip = plus p.entry 114 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.regs.rsp = p.sp-88+56 := by
    change u.regs.rsp+40+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore3 : t3.mem.readSize .q t3.regs.rsp = s.regs.r13 := by
    rw [sp3];exact stable.stored 3 (by decide)
  let t4 : Cpu := {t1 with regs := {t1.regs with rsp := t3.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13}, rip := t3.rip+2}
  have step3 : op415d t3 = t4 := by
    rw [op415d,restore3] <;> rfl
  have ev3 : observe t3 ⟨.pop .q (.reg .r13), 2⟩ = ⟨plus p.entry 114,2,Operand.data .clock .windowsX86 p (.frame .read 56 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp3,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc4 : t4.rip = plus p.entry 116 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.regs.rsp = p.sp-88+64 := by
    change u.regs.rsp+40+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore2 : t4.mem.readSize .q t4.regs.rsp = s.regs.r12 := by
    rw [sp4];exact stable.stored 2 (by decide)
  let t5 : Cpu := {t1 with regs := {t1.regs with rsp := t4.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12}, rip := t4.rip+2}
  have step4 : op415c t4 = t5 := by
    rw [op415c,restore2] <;> rfl
  have ev4 : observe t4 ⟨.pop .q (.reg .r12), 2⟩ = ⟨plus p.entry 116,2,Operand.data .clock .windowsX86 p (.frame .read 64 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp4,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc5 : t5.rip = plus p.entry 118 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.regs.rsp = p.sp-88+72 := by
    change u.regs.rsp+40+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore1 : t5.mem.readSize .q t5.regs.rsp = s.regs.rbp := by
    rw [sp5];exact stable.stored 1 (by decide)
  let t6 : Cpu := {t1 with regs := {t1.regs with rsp := t5.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp}, rip := t5.rip+1}
  have step5 : op5d t5 = t6 := by
    rw [op5d,restore1] <;> rfl
  have ev5 : observe t5 ⟨.pop .q (.reg .rbp), 1⟩ = ⟨plus p.entry 118,1,Operand.data .clock .windowsX86 p (.frame .read 72 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp5,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc6 : t6.rip = plus p.entry 119 := by
    change t5.rip+1 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.regs.rsp = p.sp-88+80 := by
    change u.regs.rsp+40+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore0 : t6.mem.readSize .q t6.regs.rsp = s.regs.rbx := by
    rw [sp6];exact stable.stored 0 (by decide)
  let t7 : Cpu := {t1 with regs := {t1.regs with rsp := t6.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := t6.rip+1}
  have step6 : op5b t6 = t7 := by
    rw [op5b,restore0] <;> rfl
  have ev6 : observe t6 ⟨.pop .q (.reg .rbx), 1⟩ = ⟨plus p.entry 119,1,Operand.data .clock .windowsX86 p (.frame .read 80 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp6,Key.frame,frameSize,image,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc7 : t7.rip = plus p.entry 120 := by
    change t6.rip+1 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have exitSP : t7.regs.rsp = p.sp := by
    change u.regs.rsp+40+8+8+8+8+8+8 = _
    rw [sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have back : t7.mem.readSize .q t7.regs.rsp = p.ret := by
    rw [exitSP];exact savedReturn (t := u) e stable.broad
  have canReturn : canonical (t7.mem.readSize .q t7.regs.rsp) = true := by
    rw [back];exact e.canonicalReturn
  let t8 : Cpu := {t1 with regs := {t1.regs with rsp := t7.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := p.ret}
  have step7 : opc3 t7 = t8 := by
    rw [opc3,back] <;> rfl
  have ev7 : observe t7 ⟨.ret, 1⟩ = ⟨plus p.entry 120,1,Operand.data .clock .windowsX86 p .popReturn⟩ := by
    simp [observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,exitSP]
  refine ⟨t8,?_,?_⟩
  rotate_left
  · have top : t8.regs.rsp = s.regs.rsp+8 := by
      change t7.regs.rsp+8 = _
      rw [exitSP,e.sp]
    have back : t8.rip = s.mem.readSize .q s.regs.rsp := by
      change p.ret = _
      rw [e.sp,e.ret]
    have keep : CoreKeep s t8 :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,stable.df,stable.fs,stable.gs,stable.csr⟩
    exact ⟨rfl,⟨stable.live,back,top,keep⟩,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e stable.broad 106 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by rfl) pc0 stable.live ?_) ev0
  rw [op4883c428_eq u stable.live]
  refine congrStep (bodyStep (t := t1) e stable.broad 110 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r15), 2⟩ (by rfl) pc1 stable.live ?_) ev1
  rw [op415f_eq t1 stable.live,step1]
  refine congrStep (bodyStep (t := t2) e stable.broad 112 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r14), 2⟩ (by rfl) pc2 stable.live ?_) ev2
  rw [op415e_eq t2 stable.live,step2]
  refine congrStep (bodyStep (t := t3) e stable.broad 114 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r13), 2⟩ (by rfl) pc3 stable.live ?_) ev3
  rw [op415d_eq t3 stable.live,step3]
  refine congrStep (bodyStep (t := t4) e stable.broad 116 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r12), 2⟩ (by rfl) pc4 stable.live ?_) ev4
  rw [op415c_eq t4 stable.live,step4]
  refine congrStep (bodyStep (t := t5) e stable.broad 118 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbp), 1⟩ (by rfl) pc5 stable.live ?_) ev5
  rw [op5d_eq t5 stable.live,step5]
  refine congrStep (bodyStep (t := t6) e stable.broad 119 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbx), 1⟩ (by rfl) pc6 stable.live ?_) ev6
  rw [op5b_eq t6 stable.live,step6]
  refine congrStep (bodyStep (t := t7) e stable.broad 120 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc7 stable.live ?_) ev7
  rw [opc3_eq t7 stable.live canReturn,step7]
  exact .nil _


end Quic.ShellTime.X86_64
