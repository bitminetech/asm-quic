import Proofs.QuicShellBindX86Prepare

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report}

theorem args_only_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 135 r (some fd))
    (value : intAt u.mem (optPtr .linuxX86 p) = 1) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 135 3 .none,cpu .bind .linuxX86 p 138 5 .none,cpu .bind .linuxX86 p 143 5 .none,cpu .bind .linuxX86 p 148 5 .none,cpu .bind .linuxX86 p 153 6 .none,cpu .bind .linuxX86 p 159 5 .none] t ∧
      Positioned .linux p s t 164 r (some fd) ∧
      intAt t.mem (optPtr .linuxX86 p) = 1 ∧
      Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) (.provider (ShellBind.only .linux fd)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have ptr : u.regs.rsp+40 = optPtr .linuxX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .linuxX86) (optPtr .linuxX86 p) 4 :=
    g.room 40 4 (by decide) (by decide)
  let t1 := op4c89ef u
  have pc0 : u.rip = plus p.entry 135 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 135,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbe29000000 t1
  have pc1 : t1.rip = plus p.entry 138 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.imm 41), 5⟩ = ⟨plus p.entry 138,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opba1a000000 t2
  have pc2 : t2.rip = plus p.entry 143 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdx) (.imm 26), 5⟩ = ⟨plus p.entry 143,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4c8d542428 t3
  have pc3 : t3.rip = plus p.entry 148 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .r10 {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 148,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b804000000 t4
  have pc4 : t4.rip = plus p.entry 153 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ = ⟨plus p.entry 153,6,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opb836000000 t5
  have pc5 : t5.rip = plus p.entry 159 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .rax) (.imm 54), 5⟩ = ⟨plus p.entry 159,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 164 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 135 3 .none,cpu .bind .linuxX86 p 138 5 .none,cpu .bind .linuxX86 p 143 5 .none,cpu .bind .linuxX86 p 148 5 .none,cpu .bind .linuxX86 p 153 6 .none,cpu .bind .linuxX86 p 159 5 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 135 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 138 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 41), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbe29000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 143 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 26), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opba1a000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 148 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r10 {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4c8d542428_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 153 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b804000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 159 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 54), 5⟩ (by rfl) pc5 h.live ?_) ev5
    rw [opb836000000_eq t5 h.live]
    exact .nil _
  refine ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.regs.rsp+40) 4
    rw [ptr];exact room
  · change intAt u.mem (u.regs.rsp+40) = 1
    rw [ptr];exact value

theorem args_recv_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 182 r (some fd))
    (value : intAt u.mem (optPtr .linuxX86 p) = 4194304) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 182 3 .none,cpu .bind .linuxX86 p 185 5 .none,cpu .bind .linuxX86 p 190 5 .none,cpu .bind .linuxX86 p 195 5 .none,cpu .bind .linuxX86 p 200 6 .none,cpu .bind .linuxX86 p 206 5 .none] t ∧
      Positioned .linux p s t 211 r (some fd) ∧
      intAt t.mem (optPtr .linuxX86 p) = 4194304 ∧
      Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) (.provider (ShellBind.buffer .linux fd true)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have ptr : u.regs.rsp+40 = optPtr .linuxX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .linuxX86) (optPtr .linuxX86 p) 4 :=
    g.room 40 4 (by decide) (by decide)
  let t1 := op4c89ef u
  have pc0 : u.rip = plus p.entry 182 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 182,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbe01000000 t1
  have pc1 : t1.rip = plus p.entry 185 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ = ⟨plus p.entry 185,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opba08000000 t2
  have pc2 : t2.rip = plus p.entry 190 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ = ⟨plus p.entry 190,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4c8d542428 t3
  have pc3 : t3.rip = plus p.entry 195 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .r10 {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 195,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b804000000 t4
  have pc4 : t4.rip = plus p.entry 200 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ = ⟨plus p.entry 200,6,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opb836000000 t5
  have pc5 : t5.rip = plus p.entry 206 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .rax) (.imm 54), 5⟩ = ⟨plus p.entry 206,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 211 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 182 3 .none,cpu .bind .linuxX86 p 185 5 .none,cpu .bind .linuxX86 p 190 5 .none,cpu .bind .linuxX86 p 195 5 .none,cpu .bind .linuxX86 p 200 6 .none,cpu .bind .linuxX86 p 206 5 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 182 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 185 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbe01000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 190 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opba08000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 195 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r10 {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4c8d542428_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 200 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b804000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 206 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 54), 5⟩ (by rfl) pc5 h.live ?_) ev5
    rw [opb836000000_eq t5 h.live]
    exact .nil _
  refine ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.regs.rsp+40) 4
    rw [ptr];exact room
  · change intAt u.mem (u.regs.rsp+40) = 4194304
    rw [ptr];exact value

theorem args_send_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 213 r (some fd))
    (value : intAt u.mem (optPtr .linuxX86 p) = 4194304) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 213 3 .none,cpu .bind .linuxX86 p 216 5 .none,cpu .bind .linuxX86 p 221 5 .none,cpu .bind .linuxX86 p 226 5 .none,cpu .bind .linuxX86 p 231 6 .none,cpu .bind .linuxX86 p 237 5 .none] t ∧
      Positioned .linux p s t 242 r (some fd) ∧
      intAt t.mem (optPtr .linuxX86 p) = 4194304 ∧
      Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) (.provider (ShellBind.buffer .linux fd false)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have ptr : u.regs.rsp+40 = optPtr .linuxX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .linuxX86) (optPtr .linuxX86 p) 4 :=
    g.room 40 4 (by decide) (by decide)
  let t1 := op4c89ef u
  have pc0 : u.rip = plus p.entry 213 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 213,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbe01000000 t1
  have pc1 : t1.rip = plus p.entry 216 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ = ⟨plus p.entry 216,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opba07000000 t2
  have pc2 : t2.rip = plus p.entry 221 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ = ⟨plus p.entry 221,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4c8d542428 t3
  have pc3 : t3.rip = plus p.entry 226 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .r10 {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 226,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b804000000 t4
  have pc4 : t4.rip = plus p.entry 231 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ = ⟨plus p.entry 231,6,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opb836000000 t5
  have pc5 : t5.rip = plus p.entry 237 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .rax) (.imm 54), 5⟩ = ⟨plus p.entry 237,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 242 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 213 3 .none,cpu .bind .linuxX86 p 216 5 .none,cpu .bind .linuxX86 p 221 5 .none,cpu .bind .linuxX86 p 226 5 .none,cpu .bind .linuxX86 p 231 6 .none,cpu .bind .linuxX86 p 237 5 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 213 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 216 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbe01000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 221 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opba07000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 226 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r10 {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4c8d542428_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 231 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b804000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 237 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 54), 5⟩ (by rfl) pc5 h.live ?_) ev5
    rw [opb836000000_eq t5 h.live]
    exact .nil _
  refine ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.regs.rsp+40) 4
    rw [ptr];exact room
  · change intAt u.mem (u.regs.rsp+40) = 4194304
    rw [ptr];exact value


theorem args_only_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 239 r (some fd)) (fit : fd.toNat < 2^31)
    (value : intAt u.mem (optPtr .macosX86 p) = 1) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 239 3 .none,cpu .bind .macosX86 p 242 5 .none,cpu .bind .macosX86 p 247 5 .none,cpu .bind .macosX86 p 252 5 .none,cpu .bind .macosX86 p 257 6 .none] t ∧
      Positioned .macos p s t 263 r (some fd) ∧
      intAt t.mem (optPtr .macosX86 p) = 1 ∧
      preArgs .macos p t (.api 1) (.provider (ShellBind.only .macos fd)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .macosX86 := h.sp
  have ptr : u.regs.rsp+40 = optPtr .macosX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .macosX86) (optPtr .macosX86 p) 4 :=
    g.room 40 4 (by decide) (by decide)
  let t1 := op4489ef u
  have pc0 : u.rip = plus p.entry 239 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 239,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbe29000000 t1
  have pc1 : t1.rip = plus p.entry 242 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.imm 41), 5⟩ = ⟨plus p.entry 242,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opba1b000000 t2
  have pc2 : t2.rip = plus p.entry 247 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdx) (.imm 27), 5⟩ = ⟨plus p.entry 247,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488d4c2428 t3
  have pc3 : t3.rip = plus p.entry 252 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 252,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b804000000 t4
  have pc4 : t4.rip = plus p.entry 257 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ = ⟨plus p.entry 257,6,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 263 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 239 3 .none,cpu .bind .macosX86 p 242 5 .none,cpu .bind .macosX86 p 247 5 .none,cpu .bind .macosX86 p 252 5 .none,cpu .bind .macosX86 p 257 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 239 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4489ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 242 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 41), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbe29000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 247 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 27), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opba1b000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 252 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d4c2428_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 257 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b804000000_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  intro m fr
  have data : intAt m (optPtr .macosX86 p) = 1 :=
    (intReturn g fr 40 (by decide)).trans value
  have handle : Value.trunc .d u.regs.r13 = fd := by
    rw [truncD,h.handle fd rfl]
    exact narrowHandle fit
  refine ⟨rfl,handle,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.regs.rsp+40) 4
    rw [ptr];exact room
  · change intAt m (u.regs.rsp+40) = 1
    rw [ptr];exact data

theorem args_recv_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 284 r (some fd)) (fit : fd.toNat < 2^31)
    (value : intAt u.mem (optPtr .macosX86 p) = 4194304) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 284 3 .none,cpu .bind .macosX86 p 287 5 .none,cpu .bind .macosX86 p 292 5 .none,cpu .bind .macosX86 p 297 5 .none,cpu .bind .macosX86 p 302 6 .none] t ∧
      Positioned .macos p s t 308 r (some fd) ∧
      intAt t.mem (optPtr .macosX86 p) = 4194304 ∧
      preArgs .macos p t (.api 1) (.provider (ShellBind.buffer .macos fd true)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .macosX86 := h.sp
  have ptr : u.regs.rsp+40 = optPtr .macosX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .macosX86) (optPtr .macosX86 p) 4 :=
    g.room 40 4 (by decide) (by decide)
  let t1 := op4489ef u
  have pc0 : u.rip = plus p.entry 284 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 284,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbeffff0000 t1
  have pc1 : t1.rip = plus p.entry 287 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.imm 65535), 5⟩ = ⟨plus p.entry 287,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opba02100000 t2
  have pc2 : t2.rip = plus p.entry 292 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdx) (.imm 4098), 5⟩ = ⟨plus p.entry 292,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488d4c2428 t3
  have pc3 : t3.rip = plus p.entry 297 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 297,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b804000000 t4
  have pc4 : t4.rip = plus p.entry 302 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ = ⟨plus p.entry 302,6,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 308 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 284 3 .none,cpu .bind .macosX86 p 287 5 .none,cpu .bind .macosX86 p 292 5 .none,cpu .bind .macosX86 p 297 5 .none,cpu .bind .macosX86 p 302 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 284 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4489ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 287 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 65535), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbeffff0000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 292 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 4098), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opba02100000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 297 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d4c2428_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 302 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b804000000_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  intro m fr
  have data : intAt m (optPtr .macosX86 p) = 4194304 :=
    (intReturn g fr 40 (by decide)).trans value
  have handle : Value.trunc .d u.regs.r13 = fd := by
    rw [truncD,h.handle fd rfl]
    exact narrowHandle fit
  refine ⟨rfl,handle,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.regs.rsp+40) 4
    rw [ptr];exact room
  · change intAt m (u.regs.rsp+40) = 4194304
    rw [ptr];exact data

theorem args_send_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 313 r (some fd)) (fit : fd.toNat < 2^31)
    (value : intAt u.mem (optPtr .macosX86 p) = 4194304) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 313 3 .none,cpu .bind .macosX86 p 316 5 .none,cpu .bind .macosX86 p 321 5 .none,cpu .bind .macosX86 p 326 5 .none,cpu .bind .macosX86 p 331 6 .none] t ∧
      Positioned .macos p s t 337 r (some fd) ∧
      intAt t.mem (optPtr .macosX86 p) = 4194304 ∧
      preArgs .macos p t (.api 1) (.provider (ShellBind.buffer .macos fd false)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .macosX86 := h.sp
  have ptr : u.regs.rsp+40 = optPtr .macosX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .macosX86) (optPtr .macosX86 p) 4 :=
    g.room 40 4 (by decide) (by decide)
  let t1 := op4489ef u
  have pc0 : u.rip = plus p.entry 313 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 313,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbeffff0000 t1
  have pc1 : t1.rip = plus p.entry 316 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.imm 65535), 5⟩ = ⟨plus p.entry 316,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opba01100000 t2
  have pc2 : t2.rip = plus p.entry 321 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdx) (.imm 4097), 5⟩ = ⟨plus p.entry 321,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488d4c2428 t3
  have pc3 : t3.rip = plus p.entry 326 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 326,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b804000000 t4
  have pc4 : t4.rip = plus p.entry 331 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ = ⟨plus p.entry 331,6,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 337 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 313 3 .none,cpu .bind .macosX86 p 316 5 .none,cpu .bind .macosX86 p 321 5 .none,cpu .bind .macosX86 p 326 5 .none,cpu .bind .macosX86 p 331 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 313 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4489ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 316 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 65535), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbeffff0000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 321 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 4097), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opba01100000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 326 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d4c2428_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 331 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b804000000_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  intro m fr
  have data : intAt m (optPtr .macosX86 p) = 4194304 :=
    (intReturn g fr 40 (by decide)).trans value
  have handle : Value.trunc .d u.regs.r13 = fd := by
    rw [truncD,h.handle fd rfl]
    exact narrowHandle fit
  refine ⟨rfl,handle,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.regs.rsp+40) 4
    rw [ptr];exact room
  · change intAt m (u.regs.rsp+40) = 4194304
    rw [ptr];exact data



theorem fifth (g : Geometry .bind .windowsX86 p) (h : Positioned .windows p s u off r (some fd))
    (v : Word) :
    let m := u.mem.writeSize .q (u.regs.rsp+32) 4
    intAt u.mem (optPtr .windowsX86 p) = v →
    MemoryFrame (transient .windows p) u.mem m ∧
    intAt m (optPtr .windowsX86 p) = v ∧
    m.readSize .q (plus (p.frame .bind .windowsX86) 32) = 4 := by
  intro m value
  have slot : MemoryFrame (ShellSockaddr.Within (plus (p.frame .bind .windowsX86) 32) 8) u.mem m := by
    unfold m
    rw [show u.regs.rsp+32 = plus (p.frame .bind .windowsX86) 32 by rw [h.sp];rfl]
    exact MemoryFrame.word u.mem (plus (p.frame .bind .windowsX86) 32) 4 (fun i hi => ⟨i,hi,rfl⟩)
  refine ⟨MemoryFrame.weaken slot (scratchSafe (os := .windows) g (off := 32) (n := 8) ⟨by decide,by decide⟩),
    (intOutside slot (optPtr .windowsX86 p) ?_).trans value,?_⟩
  · rintro i hi ⟨j,hj,eq⟩
    change plus (p.frame .bind .windowsX86) 84 + BitVec.ofNat 64 i =
      plus (p.frame .bind .windowsX86) 32 + BitVec.ofNat 64 j at eq
    unfold plus at eq
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
    have bad := congrArg (fun v : Word => (v-p.frame .bind .windowsX86).toNat) eq
    simp only [BitVec.add_comm (p.frame .bind .windowsX86),BitVec.add_sub_cancel,
      BitVec.toNat_ofNat] at bad
    omega
  · unfold m
    rw [show u.regs.rsp+32 = plus (p.frame .bind .windowsX86) 32 by rw [h.sp];rfl]
    exact Quic.DerIntGet.X86_64.readWordWrite u.mem (plus (p.frame .bind .windowsX86) 32) 4

theorem args_only_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 211 r (some fd))
    (value : intAt u.mem (optPtr .windowsX86 p) = 1) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 211 3 .none,cpu .bind .windowsX86 p 214 5 .none,cpu .bind .windowsX86 p 219 6 .none,cpu .bind .windowsX86 p 225 5 .none,cpu .bind .windowsX86 p 230 9 (.frame .write 32 8)] t ∧
      Positioned .windows p s t 239 r (some fd) ∧
      intAt t.mem (optPtr .windowsX86 p) = 1 ∧
      preArgs .windows p t (.api 1) (.provider (ShellBind.only .windows fd)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have ptr : u.regs.rsp+84 = optPtr .windowsX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsX86) (optPtr .windowsX86 p) 4 :=
    g.room 84 4 (by decide) (by decide)
  obtain ⟨frame,stored,len⟩ := fifth g h _ value
  obtain ⟨broad,saved,draft⟩ := Positioned.stack g h frame
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 211 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 211,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opba29000000 t1
  have pc1 : t1.rip = plus p.entry 214 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rdx) (.imm 41), 5⟩ = ⟨plus p.entry 214,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op41b81b000000 t2
  have pc2 : t2.rip = plus p.entry 219 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .r8) (.imm 27), 6⟩ = ⟨plus p.entry 219,6,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4c8d4c2454 t3
  have pc3 : t3.rip = plus p.entry 225 := by
    change t2.rip+6 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩ = ⟨plus p.entry 225,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op48c744242004000000 t4
  have pc4 : t4.rip = plus p.entry 230 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩ = ⟨plus p.entry 230,9,Operand.data .bind .windowsX86 p (.frame .write 32 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t4.regs.rsp = p.frame .bind .windowsX86 from sp,plus]
  have loc : t5.rip = plus p.entry 239 := by
    change t4.rip+9 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 211 3 .none,cpu .bind .windowsX86 p 214 5 .none,cpu .bind .windowsX86 p 219 6 .none,cpu .bind .windowsX86 p 225 5 .none,cpu .bind .windowsX86 p 230 9 (.frame .write 32 8)] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 211 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 214 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 41), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opba29000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 219 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 27), 6⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op41b81b000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 225 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4c8d4c2454_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 230 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op48c744242004000000_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨broad,saved,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,
    stored,?_⟩
  intro m fr
  have data : intAt m (optPtr .windowsX86 p) = 1 :=
    (intReturn g fr 84 (by decide)).trans stored
  have length : m.readSize .q (u.regs.rsp-8+40) = 4 := by
    rw [sp,show p.frame .bind .windowsX86-8+40 = plus (p.frame .bind .windowsX86) 32 by
        unfold plus;bv_omega]
    exact (wordReturn g fr 32 (by decide)).trans len
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,length⟩
  · change inside _ (u.regs.rsp+84) 4
    rw [ptr];exact room
  · change intAt m (u.regs.rsp+84) = 1
    rw [ptr];exact data

theorem args_recv_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 260 r (some fd))
    (value : intAt u.mem (optPtr .windowsX86 p) = 4194304) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 260 3 .none,cpu .bind .windowsX86 p 263 5 .none,cpu .bind .windowsX86 p 268 6 .none,cpu .bind .windowsX86 p 274 5 .none,cpu .bind .windowsX86 p 279 9 (.frame .write 32 8)] t ∧
      Positioned .windows p s t 288 r (some fd) ∧
      intAt t.mem (optPtr .windowsX86 p) = 4194304 ∧
      preArgs .windows p t (.api 1) (.provider (ShellBind.buffer .windows fd true)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have ptr : u.regs.rsp+84 = optPtr .windowsX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsX86) (optPtr .windowsX86 p) 4 :=
    g.room 84 4 (by decide) (by decide)
  obtain ⟨frame,stored,len⟩ := fifth g h _ value
  obtain ⟨broad,saved,draft⟩ := Positioned.stack g h frame
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 260 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 260,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbaffff0000 t1
  have pc1 : t1.rip = plus p.entry 263 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rdx) (.imm 65535), 5⟩ = ⟨plus p.entry 263,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op41b802100000 t2
  have pc2 : t2.rip = plus p.entry 268 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .r8) (.imm 4098), 6⟩ = ⟨plus p.entry 268,6,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4c8d4c2454 t3
  have pc3 : t3.rip = plus p.entry 274 := by
    change t2.rip+6 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩ = ⟨plus p.entry 274,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op48c744242004000000 t4
  have pc4 : t4.rip = plus p.entry 279 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩ = ⟨plus p.entry 279,9,Operand.data .bind .windowsX86 p (.frame .write 32 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t4.regs.rsp = p.frame .bind .windowsX86 from sp,plus]
  have loc : t5.rip = plus p.entry 288 := by
    change t4.rip+9 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 260 3 .none,cpu .bind .windowsX86 p 263 5 .none,cpu .bind .windowsX86 p 268 6 .none,cpu .bind .windowsX86 p 274 5 .none,cpu .bind .windowsX86 p 279 9 (.frame .write 32 8)] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 260 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 263 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 65535), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbaffff0000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 268 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4098), 6⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op41b802100000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 274 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4c8d4c2454_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 279 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op48c744242004000000_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨broad,saved,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,
    stored,?_⟩
  intro m fr
  have data : intAt m (optPtr .windowsX86 p) = 4194304 :=
    (intReturn g fr 84 (by decide)).trans stored
  have length : m.readSize .q (u.regs.rsp-8+40) = 4 := by
    rw [sp,show p.frame .bind .windowsX86-8+40 = plus (p.frame .bind .windowsX86) 32 by
        unfold plus;bv_omega]
    exact (wordReturn g fr 32 (by decide)).trans len
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,length⟩
  · change inside _ (u.regs.rsp+84) 4
    rw [ptr];exact room
  · change intAt m (u.regs.rsp+84) = 4194304
    rw [ptr];exact data

theorem args_send_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 293 r (some fd))
    (value : intAt u.mem (optPtr .windowsX86 p) = 4194304) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 293 3 .none,cpu .bind .windowsX86 p 296 5 .none,cpu .bind .windowsX86 p 301 6 .none,cpu .bind .windowsX86 p 307 5 .none,cpu .bind .windowsX86 p 312 9 (.frame .write 32 8)] t ∧
      Positioned .windows p s t 321 r (some fd) ∧
      intAt t.mem (optPtr .windowsX86 p) = 4194304 ∧
      preArgs .windows p t (.api 1) (.provider (ShellBind.buffer .windows fd false)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have ptr : u.regs.rsp+84 = optPtr .windowsX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsX86) (optPtr .windowsX86 p) 4 :=
    g.room 84 4 (by decide) (by decide)
  obtain ⟨frame,stored,len⟩ := fifth g h _ value
  obtain ⟨broad,saved,draft⟩ := Positioned.stack g h frame
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 293 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 293,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opbaffff0000 t1
  have pc1 : t1.rip = plus p.entry 296 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rdx) (.imm 65535), 5⟩ = ⟨plus p.entry 296,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op41b801100000 t2
  have pc2 : t2.rip = plus p.entry 301 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .r8) (.imm 4097), 6⟩ = ⟨plus p.entry 301,6,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4c8d4c2454 t3
  have pc3 : t3.rip = plus p.entry 307 := by
    change t2.rip+6 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩ = ⟨plus p.entry 307,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op48c744242004000000 t4
  have pc4 : t4.rip = plus p.entry 312 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩ = ⟨plus p.entry 312,9,Operand.data .bind .windowsX86 p (.frame .write 32 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t4.regs.rsp = p.frame .bind .windowsX86 from sp,plus]
  have loc : t5.rip = plus p.entry 321 := by
    change t4.rip+9 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 293 3 .none,cpu .bind .windowsX86 p 296 5 .none,cpu .bind .windowsX86 p 301 6 .none,cpu .bind .windowsX86 p 307 5 .none,cpu .bind .windowsX86 p 312 9 (.frame .write 32 8)] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 293 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 296 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 65535), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbaffff0000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 301 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 4097), 6⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op41b801100000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 307 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r9 {base := some .rsp, disp := 84}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4c8d4c2454_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 312 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 4), 9⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op48c744242004000000_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨broad,saved,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,
    stored,?_⟩
  intro m fr
  have data : intAt m (optPtr .windowsX86 p) = 4194304 :=
    (intReturn g fr 84 (by decide)).trans stored
  have length : m.readSize .q (u.regs.rsp-8+40) = 4 := by
    rw [sp,show p.frame .bind .windowsX86-8+40 = plus (p.frame .bind .windowsX86) 32 by
        unfold plus;bv_omega]
    exact (wordReturn g fr 32 (by decide)).trans len
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,length⟩
  · change inside _ (u.regs.rsp+84) 4
    rw [ptr];exact room
  · change intAt m (u.regs.rsp+84) = 4194304
    rw [ptr];exact data

theorem args_ioctl_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 150 r (some fd))
    (value : intAt u.mem (optPtr .windowsX86 p) = 1) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 150 3 .none,cpu .bind .windowsX86 p 153 5 .none,cpu .bind .windowsX86 p 158 5 .none] t ∧
      Positioned .windows p s t 163 r (some fd) ∧
      intAt t.mem (optPtr .windowsX86 p) = 1 ∧
      preArgs .windows p t (.api 6) (.provider (.ioctl fd 0x8004667e 1)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have ptr : u.regs.rsp+84 = optPtr .windowsX86 p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsX86) (optPtr .windowsX86 p) 4 :=
    g.room 84 4 (by decide) (by decide)
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 150 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 150,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opba7e660480 t1
  have pc1 : t1.rip = plus p.entry 153 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rdx) (.imm 2147772030), 5⟩ = ⟨plus p.entry 153,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4c8d442454 t2
  have pc2 : t2.rip = plus p.entry 158 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .r8 {base := some .rsp, disp := 84}, 5⟩ = ⟨plus p.entry 158,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 163 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 150 3 .none,cpu .bind .windowsX86 p 153 5 .none,cpu .bind .windowsX86 p 158 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 150 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 153 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 2147772030), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opba7e660480_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 158 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r8 {base := some .rsp, disp := 84}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c8d442454_eq t2 h.live]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  intro m fr
  have data : intAt m (optPtr .windowsX86 p) = 1 :=
    (intReturn g fr 84 (by decide)).trans value
  refine ⟨rfl,rfl,h.handle fd rfl,?_,ptr,?_,?_⟩
  · rfl
  · change inside _ (u.regs.rsp+84) 4
    rw [ptr];exact room
  · change intAt m (u.regs.rsp+84) = 1
    rw [ptr];exact data


end Quic.ShellUDP.Bind.X86_64.BindProof
