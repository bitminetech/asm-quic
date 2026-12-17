import Proofs.QuicShellCloseX86Clear

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem finish_linux {l : Load .linuxX86} (e : Loaded .linux l p s)
    (w : Resources) (bound : w.sockets.length ≤ 4) :
    (model .linux).Finish p w s (LoopState .linux p s w.sockets.length) := by
  constructor
  intro u h
  have g := e.geometry
  have stable := h.toStable
  have atExit : u.rip = plus p.entry 50 := h.pc
  have sp : u.regs.rsp = p.sp-56 := by simpa [profile,Key.frame,frameSize] using stable.sp
  have ctx : u.regs.r12 = p.ctx := h.ctx
  have pc0 : u.rip = plus p.entry 50 := atExit
  let t1 := op31c0 u
  have ev0 : observe u ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 50,2,Operand.data .linuxX86 p 0 .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.rip = plus p.entry 52 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t2 := op4989442408 t1
  have cleared : Cleared .linux p s u w.sockets.length t2 := by
    apply clearCount g bound stable
    change u.mem.writeSize .q (u.regs.r12+8) 0 = _
    rw [h.ctx]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩ = ⟨plus p.entry 52,5,Operand.data .linuxX86 p 0 (.count .write 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> exact ctx
  have pc2 : t2.rip = plus p.entry 57 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t3 := op4883c408 t2
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ = ⟨plus p.entry 57,4,Operand.data .linuxX86 p 0 .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have pc3 : t3.rip = plus p.entry 61 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.regs.rsp = p.sp-56+8 := by
    change u.regs.rsp+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore5 : t3.mem.readSize .q t3.regs.rsp = s.regs.r15 := by
    rw [sp3];exact cleared.stored 5 (by decide)
  let t4 : Cpu := {t3 with regs := {t3.regs with rsp := t3.regs.rsp+8, r15 := s.regs.r15}, rip := t3.rip+2}
  have step3 : op415f t3 = t4 := by
    rw [op415f,restore5] <;> rfl
  have ev3 : observe t3 ⟨.pop .q (.reg .r15), 2⟩ = ⟨plus p.entry 61,2,Operand.data .linuxX86 p 0 (.frame .read 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp3,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc4 : t4.rip = plus p.entry 63 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.regs.rsp = p.sp-56+16 := by
    change u.regs.rsp+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore4 : t4.mem.readSize .q t4.regs.rsp = s.regs.r14 := by
    rw [sp4];exact cleared.stored 4 (by decide)
  let t5 : Cpu := {t3 with regs := {t3.regs with rsp := t4.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14}, rip := t4.rip+2}
  have step4 : op415e t4 = t5 := by
    rw [op415e,restore4] <;> rfl
  have ev4 : observe t4 ⟨.pop .q (.reg .r14), 2⟩ = ⟨plus p.entry 63,2,Operand.data .linuxX86 p 0 (.frame .read 16 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp4,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc5 : t5.rip = plus p.entry 65 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.regs.rsp = p.sp-56+24 := by
    change u.regs.rsp+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore3 : t5.mem.readSize .q t5.regs.rsp = s.regs.r13 := by
    rw [sp5];exact cleared.stored 3 (by decide)
  let t6 : Cpu := {t3 with regs := {t3.regs with rsp := t5.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13}, rip := t5.rip+2}
  have step5 : op415d t5 = t6 := by
    rw [op415d,restore3] <;> rfl
  have ev5 : observe t5 ⟨.pop .q (.reg .r13), 2⟩ = ⟨plus p.entry 65,2,Operand.data .linuxX86 p 0 (.frame .read 24 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp5,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc6 : t6.rip = plus p.entry 67 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.regs.rsp = p.sp-56+32 := by
    change u.regs.rsp+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore2 : t6.mem.readSize .q t6.regs.rsp = s.regs.r12 := by
    rw [sp6];exact cleared.stored 2 (by decide)
  let t7 : Cpu := {t3 with regs := {t3.regs with rsp := t6.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12}, rip := t6.rip+2}
  have step6 : op415c t6 = t7 := by
    rw [op415c,restore2] <;> rfl
  have ev6 : observe t6 ⟨.pop .q (.reg .r12), 2⟩ = ⟨plus p.entry 67,2,Operand.data .linuxX86 p 0 (.frame .read 32 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp6,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc7 : t7.rip = plus p.entry 69 := by
    change t6.rip+2 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have sp7 : t7.regs.rsp = p.sp-56+40 := by
    change u.regs.rsp+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore1 : t7.mem.readSize .q t7.regs.rsp = s.regs.rbp := by
    rw [sp7];exact cleared.stored 1 (by decide)
  let t8 : Cpu := {t3 with regs := {t3.regs with rsp := t7.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp}, rip := t7.rip+1}
  have step7 : op5d t7 = t8 := by
    rw [op5d,restore1] <;> rfl
  have ev7 : observe t7 ⟨.pop .q (.reg .rbp), 1⟩ = ⟨plus p.entry 69,1,Operand.data .linuxX86 p 0 (.frame .read 40 8)⟩ := by
    simp [observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp7,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc8 : t8.rip = plus p.entry 70 := by
    change t7.rip+1 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have sp8 : t8.regs.rsp = p.sp-56+48 := by
    change u.regs.rsp+8+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore0 : t8.mem.readSize .q t8.regs.rsp = s.regs.rbx := by
    rw [sp8];exact cleared.stored 0 (by decide)
  let t9 : Cpu := {t3 with regs := {t3.regs with rsp := t8.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := t8.rip+1}
  have step8 : op5b t8 = t9 := by
    rw [op5b,restore0] <;> rfl
  have ev8 : observe t8 ⟨.pop .q (.reg .rbx), 1⟩ = ⟨plus p.entry 70,1,Operand.data .linuxX86 p 0 (.frame .read 48 8)⟩ := by
    simp [observe,pc8,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp8,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc9 : t9.rip = plus p.entry 71 := by
    change t8.rip+1 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have exitSP : t9.regs.rsp = p.sp := by
    change u.regs.rsp+8+8+8+8+8+8+8 = _
    rw [sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have back : t9.mem.readSize .q t9.regs.rsp = p.ret := by
    rw [exitSP];exact savedReturn (t := t2) e cleared.broad
  have canReturn : canonical (t9.mem.readSize .q t9.regs.rsp) = true := by
    rw [back];exact e.canonicalReturn
  let t10 : Cpu := {t3 with regs := {t3.regs with rsp := t9.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := p.ret}
  have step9 : opc3 t9 = t10 := by
    rw [opc3,back] <;> rfl
  have ev9 : observe t9 ⟨.ret, 1⟩ = ⟨plus p.entry 71,1,Operand.data .linuxX86 p 0 .popReturn⟩ := by
    simp [observe,pc9,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,exitSP]
  refine ⟨t10,?_,?_⟩
  rotate_left
  · have top : t10.regs.rsp = s.regs.rsp+8 := by
      change t9.regs.rsp+8 = _
      rw [exitSP,e.sp]
    have back : t10.rip = s.mem.readSize .q s.regs.rsp := by
      change p.ret = _
      rw [e.sp,e.ret]
    have keep : CoreKeep s t10 :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,stable.df,stable.fs,stable.gs,stable.csr⟩
    exact ⟨rfl,⟨stable.live,back,top,keep⟩,cleared.frame,rfl,congrArg some cleared.reset,
      ⟨cleared.kept.header,cleared.kept.descriptor,cleared.kept.earlier⟩⟩
  refine congrStep (bodyStep (t := u) e stable.broad 50 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 stable.live ?_) ev0
  rw [op31c0_eq u stable.live]
  refine congrStep (bodyStep (t := t1) e stable.broad 52 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩ (by rfl) pc1 stable.live ?_) ev1
  rw [op4989442408_eq t1 stable.live]
  refine congrStep (bodyStep (t := t2) e cleared.broad 57 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ (by rfl) pc2 stable.live ?_) ev2
  rw [op4883c408_eq t2 stable.live]
  refine congrStep (bodyStep (t := t3) e cleared.broad 61 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r15), 2⟩ (by rfl) pc3 stable.live ?_) ev3
  rw [op415f_eq t3 stable.live,step3]
  refine congrStep (bodyStep (t := t4) e cleared.broad 63 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r14), 2⟩ (by rfl) pc4 stable.live ?_) ev4
  rw [op415e_eq t4 stable.live,step4]
  refine congrStep (bodyStep (t := t5) e cleared.broad 65 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r13), 2⟩ (by rfl) pc5 stable.live ?_) ev5
  rw [op415d_eq t5 stable.live,step5]
  refine congrStep (bodyStep (t := t6) e cleared.broad 67 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r12), 2⟩ (by rfl) pc6 stable.live ?_) ev6
  rw [op415c_eq t6 stable.live,step6]
  refine congrStep (bodyStep (t := t7) e cleared.broad 69 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbp), 1⟩ (by rfl) pc7 stable.live ?_) ev7
  rw [op5d_eq t7 stable.live,step7]
  refine congrStep (bodyStep (t := t8) e cleared.broad 70 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbx), 1⟩ (by rfl) pc8 stable.live ?_) ev8
  rw [op5b_eq t8 stable.live,step8]
  refine congrStep (bodyStep (t := t9) e cleared.broad 71 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc9 stable.live ?_) ev9
  rw [opc3_eq t9 stable.live canReturn,step9]
  exact .nil _

theorem finish_macos {l : Load .macosX86} (e : Loaded .macos l p s)
    (w : Resources) (bound : w.sockets.length ≤ 4) :
    (model .macos).Finish p w s (LoopState .macos p s w.sockets.length) := by
  constructor
  intro u h
  have g := e.geometry
  have stable := h.toStable
  have atExit : u.rip = plus p.entry 47 := h.pc
  have sp : u.regs.rsp = p.sp-56 := by simpa [profile,Key.frame,frameSize] using stable.sp
  have ctx : u.regs.r12 = p.ctx := h.ctx
  have pc0 : u.rip = plus p.entry 47 := atExit
  let t1 := op31c0 u
  have ev0 : observe u ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 47,2,Operand.data .macosX86 p 0 .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.rip = plus p.entry 49 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t2 := op4989442408 t1
  have cleared : Cleared .macos p s u w.sockets.length t2 := by
    apply clearCount g bound stable
    change u.mem.writeSize .q (u.regs.r12+8) 0 = _
    rw [h.ctx]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩ = ⟨plus p.entry 49,5,Operand.data .macosX86 p 0 (.count .write 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> exact ctx
  have pc2 : t2.rip = plus p.entry 54 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t3 := op4883c408 t2
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ = ⟨plus p.entry 54,4,Operand.data .macosX86 p 0 .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have pc3 : t3.rip = plus p.entry 58 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.regs.rsp = p.sp-56+8 := by
    change u.regs.rsp+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore5 : t3.mem.readSize .q t3.regs.rsp = s.regs.r15 := by
    rw [sp3];exact cleared.stored 5 (by decide)
  let t4 : Cpu := {t3 with regs := {t3.regs with rsp := t3.regs.rsp+8, r15 := s.regs.r15}, rip := t3.rip+2}
  have step3 : op415f t3 = t4 := by
    rw [op415f,restore5] <;> rfl
  have ev3 : observe t3 ⟨.pop .q (.reg .r15), 2⟩ = ⟨plus p.entry 58,2,Operand.data .macosX86 p 0 (.frame .read 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp3,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc4 : t4.rip = plus p.entry 60 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.regs.rsp = p.sp-56+16 := by
    change u.regs.rsp+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore4 : t4.mem.readSize .q t4.regs.rsp = s.regs.r14 := by
    rw [sp4];exact cleared.stored 4 (by decide)
  let t5 : Cpu := {t3 with regs := {t3.regs with rsp := t4.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14}, rip := t4.rip+2}
  have step4 : op415e t4 = t5 := by
    rw [op415e,restore4] <;> rfl
  have ev4 : observe t4 ⟨.pop .q (.reg .r14), 2⟩ = ⟨plus p.entry 60,2,Operand.data .macosX86 p 0 (.frame .read 16 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp4,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc5 : t5.rip = plus p.entry 62 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.regs.rsp = p.sp-56+24 := by
    change u.regs.rsp+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore3 : t5.mem.readSize .q t5.regs.rsp = s.regs.r13 := by
    rw [sp5];exact cleared.stored 3 (by decide)
  let t6 : Cpu := {t3 with regs := {t3.regs with rsp := t5.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13}, rip := t5.rip+2}
  have step5 : op415d t5 = t6 := by
    rw [op415d,restore3] <;> rfl
  have ev5 : observe t5 ⟨.pop .q (.reg .r13), 2⟩ = ⟨plus p.entry 62,2,Operand.data .macosX86 p 0 (.frame .read 24 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp5,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc6 : t6.rip = plus p.entry 64 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.regs.rsp = p.sp-56+32 := by
    change u.regs.rsp+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore2 : t6.mem.readSize .q t6.regs.rsp = s.regs.r12 := by
    rw [sp6];exact cleared.stored 2 (by decide)
  let t7 : Cpu := {t3 with regs := {t3.regs with rsp := t6.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12}, rip := t6.rip+2}
  have step6 : op415c t6 = t7 := by
    rw [op415c,restore2] <;> rfl
  have ev6 : observe t6 ⟨.pop .q (.reg .r12), 2⟩ = ⟨plus p.entry 64,2,Operand.data .macosX86 p 0 (.frame .read 32 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp6,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc7 : t7.rip = plus p.entry 66 := by
    change t6.rip+2 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have sp7 : t7.regs.rsp = p.sp-56+40 := by
    change u.regs.rsp+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore1 : t7.mem.readSize .q t7.regs.rsp = s.regs.rbp := by
    rw [sp7];exact cleared.stored 1 (by decide)
  let t8 : Cpu := {t3 with regs := {t3.regs with rsp := t7.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp}, rip := t7.rip+1}
  have step7 : op5d t7 = t8 := by
    rw [op5d,restore1] <;> rfl
  have ev7 : observe t7 ⟨.pop .q (.reg .rbp), 1⟩ = ⟨plus p.entry 66,1,Operand.data .macosX86 p 0 (.frame .read 40 8)⟩ := by
    simp [observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp7,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc8 : t8.rip = plus p.entry 67 := by
    change t7.rip+1 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have sp8 : t8.regs.rsp = p.sp-56+48 := by
    change u.regs.rsp+8+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore0 : t8.mem.readSize .q t8.regs.rsp = s.regs.rbx := by
    rw [sp8];exact cleared.stored 0 (by decide)
  let t9 : Cpu := {t3 with regs := {t3.regs with rsp := t8.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := t8.rip+1}
  have step8 : op5b t8 = t9 := by
    rw [op5b,restore0] <;> rfl
  have ev8 : observe t8 ⟨.pop .q (.reg .rbx), 1⟩ = ⟨plus p.entry 67,1,Operand.data .macosX86 p 0 (.frame .read 48 8)⟩ := by
    simp [observe,pc8,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp8,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc9 : t9.rip = plus p.entry 68 := by
    change t8.rip+1 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have exitSP : t9.regs.rsp = p.sp := by
    change u.regs.rsp+8+8+8+8+8+8+8 = _
    rw [sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have back : t9.mem.readSize .q t9.regs.rsp = p.ret := by
    rw [exitSP];exact savedReturn (t := t2) e cleared.broad
  have canReturn : canonical (t9.mem.readSize .q t9.regs.rsp) = true := by
    rw [back];exact e.canonicalReturn
  let t10 : Cpu := {t3 with regs := {t3.regs with rsp := t9.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := p.ret}
  have step9 : opc3 t9 = t10 := by
    rw [opc3,back] <;> rfl
  have ev9 : observe t9 ⟨.ret, 1⟩ = ⟨plus p.entry 68,1,Operand.data .macosX86 p 0 .popReturn⟩ := by
    simp [observe,pc9,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,exitSP]
  refine ⟨t10,?_,?_⟩
  rotate_left
  · have top : t10.regs.rsp = s.regs.rsp+8 := by
      change t9.regs.rsp+8 = _
      rw [exitSP,e.sp]
    have back : t10.rip = s.mem.readSize .q s.regs.rsp := by
      change p.ret = _
      rw [e.sp,e.ret]
    have keep : CoreKeep s t10 :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,stable.df,stable.fs,stable.gs,stable.csr⟩
    exact ⟨rfl,⟨stable.live,back,top,keep⟩,cleared.frame,rfl,congrArg some cleared.reset,
      ⟨cleared.kept.header,cleared.kept.descriptor,cleared.kept.earlier⟩⟩
  refine congrStep (bodyStep (t := u) e stable.broad 47 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 stable.live ?_) ev0
  rw [op31c0_eq u stable.live]
  refine congrStep (bodyStep (t := t1) e stable.broad 49 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩ (by rfl) pc1 stable.live ?_) ev1
  rw [op4989442408_eq t1 stable.live]
  refine congrStep (bodyStep (t := t2) e cleared.broad 54 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ (by rfl) pc2 stable.live ?_) ev2
  rw [op4883c408_eq t2 stable.live]
  refine congrStep (bodyStep (t := t3) e cleared.broad 58 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r15), 2⟩ (by rfl) pc3 stable.live ?_) ev3
  rw [op415f_eq t3 stable.live,step3]
  refine congrStep (bodyStep (t := t4) e cleared.broad 60 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r14), 2⟩ (by rfl) pc4 stable.live ?_) ev4
  rw [op415e_eq t4 stable.live,step4]
  refine congrStep (bodyStep (t := t5) e cleared.broad 62 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r13), 2⟩ (by rfl) pc5 stable.live ?_) ev5
  rw [op415d_eq t5 stable.live,step5]
  refine congrStep (bodyStep (t := t6) e cleared.broad 64 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r12), 2⟩ (by rfl) pc6 stable.live ?_) ev6
  rw [op415c_eq t6 stable.live,step6]
  refine congrStep (bodyStep (t := t7) e cleared.broad 66 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbp), 1⟩ (by rfl) pc7 stable.live ?_) ev7
  rw [op5d_eq t7 stable.live,step7]
  refine congrStep (bodyStep (t := t8) e cleared.broad 67 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbx), 1⟩ (by rfl) pc8 stable.live ?_) ev8
  rw [op5b_eq t8 stable.live,step8]
  refine congrStep (bodyStep (t := t9) e cleared.broad 68 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc9 stable.live ?_) ev9
  rw [opc3_eq t9 stable.live canReturn,step9]
  exact .nil _

theorem finish_windows {l : Load .windowsX86} (e : Loaded .windows l p s)
    (w : Resources) (bound : w.sockets.length ≤ 4) :
    (model .windows).Finish p w s (LoopState .windows p s w.sockets.length) := by
  constructor
  intro u h
  have g := e.geometry
  have stable := h.toStable
  have atExit : u.rip = plus p.entry 55 := h.pc
  have sp : u.regs.rsp = p.sp-88 := by simpa [profile,Key.frame,frameSize] using stable.sp
  have ctx : u.regs.r12 = p.ctx := h.ctx
  have pc0 : u.rip = plus p.entry 55 := atExit
  let t1 := op31c0 u
  have ev0 : observe u ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 55,2,Operand.data .windowsX86 p 0 .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.rip = plus p.entry 57 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t2 := op4989442408 t1
  have cleared : Cleared .windows p s u w.sockets.length t2 := by
    apply clearCount g bound stable
    change u.mem.writeSize .q (u.regs.r12+8) 0 = _
    rw [h.ctx]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩ = ⟨plus p.entry 57,5,Operand.data .windowsX86 p 0 (.count .write 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes] <;> exact ctx
  have pc2 : t2.rip = plus p.entry 62 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t3 := op4883c428 t2
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ = ⟨plus p.entry 62,4,Operand.data .windowsX86 p 0 .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have pc3 : t3.rip = plus p.entry 66 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have sp3 : t3.regs.rsp = p.sp-88+40 := by
    change u.regs.rsp+40 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore5 : t3.mem.readSize .q t3.regs.rsp = s.regs.r15 := by
    rw [sp3];exact cleared.stored 5 (by decide)
  let t4 : Cpu := {t3 with regs := {t3.regs with rsp := t3.regs.rsp+8, r15 := s.regs.r15}, rip := t3.rip+2}
  have step3 : op415f t3 = t4 := by
    rw [op415f,restore5] <;> rfl
  have ev3 : observe t3 ⟨.pop .q (.reg .r15), 2⟩ = ⟨plus p.entry 66,2,Operand.data .windowsX86 p 0 (.frame .read 40 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp3,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc4 : t4.rip = plus p.entry 68 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have sp4 : t4.regs.rsp = p.sp-88+48 := by
    change u.regs.rsp+40+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore4 : t4.mem.readSize .q t4.regs.rsp = s.regs.r14 := by
    rw [sp4];exact cleared.stored 4 (by decide)
  let t5 : Cpu := {t3 with regs := {t3.regs with rsp := t4.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14}, rip := t4.rip+2}
  have step4 : op415e t4 = t5 := by
    rw [op415e,restore4] <;> rfl
  have ev4 : observe t4 ⟨.pop .q (.reg .r14), 2⟩ = ⟨plus p.entry 68,2,Operand.data .windowsX86 p 0 (.frame .read 48 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp4,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc5 : t5.rip = plus p.entry 70 := by
    change t4.rip+2 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have sp5 : t5.regs.rsp = p.sp-88+56 := by
    change u.regs.rsp+40+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore3 : t5.mem.readSize .q t5.regs.rsp = s.regs.r13 := by
    rw [sp5];exact cleared.stored 3 (by decide)
  let t6 : Cpu := {t3 with regs := {t3.regs with rsp := t5.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13}, rip := t5.rip+2}
  have step5 : op415d t5 = t6 := by
    rw [op415d,restore3] <;> rfl
  have ev5 : observe t5 ⟨.pop .q (.reg .r13), 2⟩ = ⟨plus p.entry 70,2,Operand.data .windowsX86 p 0 (.frame .read 56 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp5,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc6 : t6.rip = plus p.entry 72 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have sp6 : t6.regs.rsp = p.sp-88+64 := by
    change u.regs.rsp+40+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore2 : t6.mem.readSize .q t6.regs.rsp = s.regs.r12 := by
    rw [sp6];exact cleared.stored 2 (by decide)
  let t7 : Cpu := {t3 with regs := {t3.regs with rsp := t6.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12}, rip := t6.rip+2}
  have step6 : op415c t6 = t7 := by
    rw [op415c,restore2] <;> rfl
  have ev6 : observe t6 ⟨.pop .q (.reg .r12), 2⟩ = ⟨plus p.entry 72,2,Operand.data .windowsX86 p 0 (.frame .read 64 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp6,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc7 : t7.rip = plus p.entry 74 := by
    change t6.rip+2 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have sp7 : t7.regs.rsp = p.sp-88+72 := by
    change u.regs.rsp+40+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore1 : t7.mem.readSize .q t7.regs.rsp = s.regs.rbp := by
    rw [sp7];exact cleared.stored 1 (by decide)
  let t8 : Cpu := {t3 with regs := {t3.regs with rsp := t7.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp}, rip := t7.rip+1}
  have step7 : op5d t7 = t8 := by
    rw [op5d,restore1] <;> rfl
  have ev7 : observe t7 ⟨.pop .q (.reg .rbp), 1⟩ = ⟨plus p.entry 74,1,Operand.data .windowsX86 p 0 (.frame .read 72 8)⟩ := by
    simp [observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp7,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc8 : t8.rip = plus p.entry 75 := by
    change t7.rip+1 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have sp8 : t8.regs.rsp = p.sp-88+80 := by
    change u.regs.rsp+40+8+8+8+8+8 = _
    rw [sp] <;> simp [BitVec.add_assoc]
  have restore0 : t8.mem.readSize .q t8.regs.rsp = s.regs.rbx := by
    rw [sp8];exact cleared.stored 0 (by decide)
  let t9 : Cpu := {t3 with regs := {t3.regs with rsp := t8.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := t8.rip+1}
  have step8 : op5b t8 = t9 := by
    rw [op5b,restore0] <;> rfl
  have ev8 : observe t8 ⟨.pop .q (.reg .rbx), 1⟩ = ⟨plus p.entry 75,1,Operand.data .windowsX86 p 0 (.frame .read 80 8)⟩ := by
    simp [observe,pc8,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp8,Key.frame,frameSize,plus,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have pc9 : t9.rip = plus p.entry 76 := by
    change t8.rip+1 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have exitSP : t9.regs.rsp = p.sp := by
    change u.regs.rsp+40+8+8+8+8+8+8 = _
    rw [sp];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have back : t9.mem.readSize .q t9.regs.rsp = p.ret := by
    rw [exitSP];exact savedReturn (t := t2) e cleared.broad
  have canReturn : canonical (t9.mem.readSize .q t9.regs.rsp) = true := by
    rw [back];exact e.canonicalReturn
  let t10 : Cpu := {t3 with regs := {t3.regs with rsp := t9.regs.rsp+8, r15 := s.regs.r15, r14 := s.regs.r14, r13 := s.regs.r13, r12 := s.regs.r12, rbp := s.regs.rbp, rbx := s.regs.rbx}, rip := p.ret}
  have step9 : opc3 t9 = t10 := by
    rw [opc3,back] <;> rfl
  have ev9 : observe t9 ⟨.ret, 1⟩ = ⟨plus p.entry 76,1,Operand.data .windowsX86 p 0 .popReturn⟩ := by
    simp [observe,pc9,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,exitSP]
  refine ⟨t10,?_,?_⟩
  rotate_left
  · have top : t10.regs.rsp = s.regs.rsp+8 := by
      change t9.regs.rsp+8 = _
      rw [exitSP,e.sp]
    have back : t10.rip = s.mem.readSize .q s.regs.rsp := by
      change p.ret = _
      rw [e.sp,e.ret]
    have keep : CoreKeep s t10 :=
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,stable.df,stable.fs,stable.gs,stable.csr⟩
    exact ⟨rfl,⟨stable.live,back,top,keep⟩,cleared.frame,rfl,congrArg some cleared.reset,
      ⟨cleared.kept.header,cleared.kept.descriptor,cleared.kept.earlier⟩⟩
  refine congrStep (bodyStep (t := u) e stable.broad 55 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 stable.live ?_) ev0
  rw [op31c0_eq u stable.live]
  refine congrStep (bodyStep (t := t1) e stable.broad 57 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .rax), 5⟩ (by rfl) pc1 stable.live ?_) ev1
  rw [op4989442408_eq t1 stable.live]
  refine congrStep (bodyStep (t := t2) e cleared.broad 62 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (by rfl) pc2 stable.live ?_) ev2
  rw [op4883c428_eq t2 stable.live]
  refine congrStep (bodyStep (t := t3) e cleared.broad 66 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r15), 2⟩ (by rfl) pc3 stable.live ?_) ev3
  rw [op415f_eq t3 stable.live,step3]
  refine congrStep (bodyStep (t := t4) e cleared.broad 68 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r14), 2⟩ (by rfl) pc4 stable.live ?_) ev4
  rw [op415e_eq t4 stable.live,step4]
  refine congrStep (bodyStep (t := t5) e cleared.broad 70 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r13), 2⟩ (by rfl) pc5 stable.live ?_) ev5
  rw [op415d_eq t5 stable.live,step5]
  refine congrStep (bodyStep (t := t6) e cleared.broad 72 2 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .r12), 2⟩ (by rfl) pc6 stable.live ?_) ev6
  rw [op415c_eq t6 stable.live,step6]
  refine congrStep (bodyStep (t := t7) e cleared.broad 74 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbp), 1⟩ (by rfl) pc7 stable.live ?_) ev7
  rw [op5d_eq t7 stable.live,step7]
  refine congrStep (bodyStep (t := t8) e cleared.broad 75 1 (by decide) (by decide) (by decide)
    ⟨.pop .q (.reg .rbx), 1⟩ (by rfl) pc8 stable.live ?_) ev8
  rw [op5b_eq t8 stable.live,step8]
  refine congrStep (bodyStep (t := t9) e cleared.broad 76 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc9 stable.live ?_) ev9
  rw [opc3_eq t9 stable.live canReturn,step9]
  exact .nil _


end Quic.ShellClose.X86_64
