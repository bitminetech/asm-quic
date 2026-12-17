import Proofs.QuicShellBindARM64Prepare

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report}

theorem args_only_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 152 r (some fd))
    (value : intAt u.mem (optPtr .linuxArm p) = 1) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 152 4 .none,cpu .bind .linuxArm p 156 4 .none,cpu .bind .linuxArm p 160 4 .none,cpu .bind .linuxArm p 164 4 .none,cpu .bind .linuxArm p 168 4 .none,cpu .bind .linuxArm p 172 4 .none] t ∧
      Positioned .linux p s t 176 r (some fd) ∧
      intAt t.mem (optPtr .linuxArm p) = 1 ∧
      Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.only .linux fd)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .linuxArm := h.sp
  have ptr : u.sp+136 = optPtr .linuxArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .linuxArm) (optPtr .linuxArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 152 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 152,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2800521 t1
  have pc1 : t1.pc = plus p.entry 156 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 1) 41 0) = ⟨plus p.entry 156,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opd2800342 t2
  have pc2 : t2.pc = plus p.entry 160 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 2) 26 0) = ⟨plus p.entry 160,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 164 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 164,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opd2800084 t4
  have pc4 : t4.pc = plus p.entry 168 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 168,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opd2801a08 t5
  have pc5 : t5.pc = plus p.entry 172 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W64 .MOVZ (.gpr 8) 208 0) = ⟨plus p.entry 172,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 176 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 152 4 .none,cpu .bind .linuxArm p 156 4 .none,cpu .bind .linuxArm p 160 4 .none,cpu .bind .linuxArm p 164 4 .none,cpu .bind .linuxArm p 168 4 .none,cpu .bind .linuxArm p 172 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨38,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨39,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 1) 41 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800521_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨40,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 2) 26 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800342_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨41,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨42,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd2800084_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨43,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 208 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opd2801a08_eq _ t5]
    exact .nil _
  refine ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 1
    rw [ptr];exact value

theorem args_recv_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 192 r (some fd))
    (value : intAt u.mem (optPtr .linuxArm p) = 4194304) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 192 4 .none,cpu .bind .linuxArm p 196 4 .none,cpu .bind .linuxArm p 200 4 .none,cpu .bind .linuxArm p 204 4 .none,cpu .bind .linuxArm p 208 4 .none,cpu .bind .linuxArm p 212 4 .none] t ∧
      Positioned .linux p s t 216 r (some fd) ∧
      intAt t.mem (optPtr .linuxArm p) = 4194304 ∧
      Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.buffer .linux fd true)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .linuxArm := h.sp
  have ptr : u.sp+136 = optPtr .linuxArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .linuxArm) (optPtr .linuxArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 192 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 192,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2800021 t1
  have pc1 : t1.pc = plus p.entry 196 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 1) 1 0) = ⟨plus p.entry 196,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opd2800102 t2
  have pc2 : t2.pc = plus p.entry 200 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 2) 8 0) = ⟨plus p.entry 200,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 204 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 204,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opd2800084 t4
  have pc4 : t4.pc = plus p.entry 208 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 208,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opd2801a08 t5
  have pc5 : t5.pc = plus p.entry 212 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W64 .MOVZ (.gpr 8) 208 0) = ⟨plus p.entry 212,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 216 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 192 4 .none,cpu .bind .linuxArm p 196 4 .none,cpu .bind .linuxArm p 200 4 .none,cpu .bind .linuxArm p 204 4 .none,cpu .bind .linuxArm p 208 4 .none,cpu .bind .linuxArm p 212 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨48,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨49,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 1) 1 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800021_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨50,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 2) 8 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800102_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨51,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨52,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd2800084_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨53,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 208 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opd2801a08_eq _ t5]
    exact .nil _
  refine ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 4194304
    rw [ptr];exact value

theorem args_send_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 220 r (some fd))
    (value : intAt u.mem (optPtr .linuxArm p) = 4194304) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 220 4 .none,cpu .bind .linuxArm p 224 4 .none,cpu .bind .linuxArm p 228 4 .none,cpu .bind .linuxArm p 232 4 .none,cpu .bind .linuxArm p 236 4 .none,cpu .bind .linuxArm p 240 4 .none] t ∧
      Positioned .linux p s t 244 r (some fd) ∧
      intAt t.mem (optPtr .linuxArm p) = 4194304 ∧
      Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.buffer .linux fd false)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .linuxArm := h.sp
  have ptr : u.sp+136 = optPtr .linuxArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .linuxArm) (optPtr .linuxArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 220 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 220,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2800021 t1
  have pc1 : t1.pc = plus p.entry 224 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 1) 1 0) = ⟨plus p.entry 224,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opd28000e2 t2
  have pc2 : t2.pc = plus p.entry 228 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 2) 7 0) = ⟨plus p.entry 228,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 232 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 232,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opd2800084 t4
  have pc4 : t4.pc = plus p.entry 236 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 236,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opd2801a08 t5
  have pc5 : t5.pc = plus p.entry 240 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W64 .MOVZ (.gpr 8) 208 0) = ⟨plus p.entry 240,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 244 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 220 4 .none,cpu .bind .linuxArm p 224 4 .none,cpu .bind .linuxArm p 228 4 .none,cpu .bind .linuxArm p 232 4 .none,cpu .bind .linuxArm p 236 4 .none,cpu .bind .linuxArm p 240 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨55,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨56,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 1) 1 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800021_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨57,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 2) 7 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd28000e2_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨58,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨59,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd2800084_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨60,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 208 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opd2801a08_eq _ t5]
    exact .nil _
  refine ⟨t6,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 4194304
    rw [ptr];exact value


theorem args_only_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 224 r (some fd))
    (value : intAt u.mem (optPtr .macosArm p) = 1) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 224 4 .none,cpu .bind .macosArm p 228 4 .none,cpu .bind .macosArm p 232 4 .none,cpu .bind .macosArm p 236 4 .none,cpu .bind .macosArm p 240 4 .none] t ∧
      Positioned .macos p s t 244 r (some fd) ∧
      intAt t.mem (optPtr .macosArm p) = 1 ∧
      Arguments .macosArm p (.api 1) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.only .macos fd)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .macosArm := h.sp
  have ptr : u.sp+136 = optPtr .macosArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .macosArm) (optPtr .macosArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 224 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 224,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op52800521 t1
  have pc1 : t1.pc = plus p.entry 228 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 1) 41 0) = ⟨plus p.entry 228,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52800362 t2
  have pc2 : t2.pc = plus p.entry 232 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 2) 27 0) = ⟨plus p.entry 232,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 236 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 236,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op52800084 t4
  have pc4 : t4.pc = plus p.entry 240 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 240,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 244 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 224 4 .none,cpu .bind .macosArm p 228 4 .none,cpu .bind .macosArm p 232 4 .none,cpu .bind .macosArm p 236 4 .none,cpu .bind .macosArm p 240 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨56,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨57,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 41 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op52800521_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨58,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 27 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52800362_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨59,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨60,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52800084_eq _ t4]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 1
    rw [ptr];exact value

theorem args_recv_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 264 r (some fd))
    (value : intAt u.mem (optPtr .macosArm p) = 4194304) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 264 4 .none,cpu .bind .macosArm p 268 4 .none,cpu .bind .macosArm p 272 4 .none,cpu .bind .macosArm p 276 4 .none,cpu .bind .macosArm p 280 4 .none] t ∧
      Positioned .macos p s t 284 r (some fd) ∧
      intAt t.mem (optPtr .macosArm p) = 4194304 ∧
      Arguments .macosArm p (.api 1) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.buffer .macos fd true)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .macosArm := h.sp
  have ptr : u.sp+136 = optPtr .macosArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .macosArm) (optPtr .macosArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 264 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 264,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op529fffe1 t1
  have pc1 : t1.pc = plus p.entry 268 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) = ⟨plus p.entry 268,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52820042 t2
  have pc2 : t2.pc = plus p.entry 272 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 2) 4098 0) = ⟨plus p.entry 272,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 276 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 276,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op52800084 t4
  have pc4 : t4.pc = plus p.entry 280 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 280,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 284 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 264 4 .none,cpu .bind .macosArm p 268 4 .none,cpu .bind .macosArm p 272 4 .none,cpu .bind .macosArm p 276 4 .none,cpu .bind .macosArm p 280 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨66,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨67,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op529fffe1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨68,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 4098 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52820042_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨69,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨70,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52800084_eq _ t4]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 4194304
    rw [ptr];exact value

theorem args_send_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 288 r (some fd))
    (value : intAt u.mem (optPtr .macosArm p) = 4194304) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 288 4 .none,cpu .bind .macosArm p 292 4 .none,cpu .bind .macosArm p 296 4 .none,cpu .bind .macosArm p 300 4 .none,cpu .bind .macosArm p 304 4 .none] t ∧
      Positioned .macos p s t 308 r (some fd) ∧
      intAt t.mem (optPtr .macosArm p) = 4194304 ∧
      Arguments .macosArm p (.api 1) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.buffer .macos fd false)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .macosArm := h.sp
  have ptr : u.sp+136 = optPtr .macosArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .macosArm) (optPtr .macosArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 288 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 288,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op529fffe1 t1
  have pc1 : t1.pc = plus p.entry 292 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) = ⟨plus p.entry 292,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52820022 t2
  have pc2 : t2.pc = plus p.entry 296 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 2) 4097 0) = ⟨plus p.entry 296,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 300 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 300,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op52800084 t4
  have pc4 : t4.pc = plus p.entry 304 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 304,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 308 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 288 4 .none,cpu .bind .macosArm p 292 4 .none,cpu .bind .macosArm p 296 4 .none,cpu .bind .macosArm p 300 4 .none,cpu .bind .macosArm p 304 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨72,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨73,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op529fffe1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨74,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 4097 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52820022_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨75,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨76,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52800084_eq _ t4]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 4194304
    rw [ptr];exact value


theorem args_only_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 204 r (some fd))
    (value : intAt u.mem (optPtr .windowsArm p) = 1) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 204 4 .none,cpu .bind .windowsArm p 208 4 .none,cpu .bind .windowsArm p 212 4 .none,cpu .bind .windowsArm p 216 4 .none,cpu .bind .windowsArm p 220 4 .none] t ∧
      Positioned .windows p s t 224 r (some fd) ∧
      intAt t.mem (optPtr .windowsArm p) = 1 ∧
      Arguments .windowsArm p (.api 1) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.only .windows fd)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .windowsArm := h.sp
  have ptr : u.sp+136 = optPtr .windowsArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsArm) (optPtr .windowsArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 204 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 204,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op52800521 t1
  have pc1 : t1.pc = plus p.entry 208 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 1) 41 0) = ⟨plus p.entry 208,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52800362 t2
  have pc2 : t2.pc = plus p.entry 212 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 2) 27 0) = ⟨plus p.entry 212,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 216 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 216,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op52800084 t4
  have pc4 : t4.pc = plus p.entry 220 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 220,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 224 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 204 4 .none,cpu .bind .windowsArm p 208 4 .none,cpu .bind .windowsArm p 212 4 .none,cpu .bind .windowsArm p 216 4 .none,cpu .bind .windowsArm p 220 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨51,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨52,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 41 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op52800521_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨53,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 27 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52800362_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨54,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨55,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52800084_eq _ t4]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 1
    rw [ptr];exact value

theorem args_recv_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 244 r (some fd))
    (value : intAt u.mem (optPtr .windowsArm p) = 4194304) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 244 4 .none,cpu .bind .windowsArm p 248 4 .none,cpu .bind .windowsArm p 252 4 .none,cpu .bind .windowsArm p 256 4 .none,cpu .bind .windowsArm p 260 4 .none] t ∧
      Positioned .windows p s t 264 r (some fd) ∧
      intAt t.mem (optPtr .windowsArm p) = 4194304 ∧
      Arguments .windowsArm p (.api 1) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.buffer .windows fd true)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .windowsArm := h.sp
  have ptr : u.sp+136 = optPtr .windowsArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsArm) (optPtr .windowsArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 244 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 244,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op529fffe1 t1
  have pc1 : t1.pc = plus p.entry 248 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) = ⟨plus p.entry 248,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52820042 t2
  have pc2 : t2.pc = plus p.entry 252 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 2) 4098 0) = ⟨plus p.entry 252,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 256 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 256,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op52800084 t4
  have pc4 : t4.pc = plus p.entry 260 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 260,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 264 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 244 4 .none,cpu .bind .windowsArm p 248 4 .none,cpu .bind .windowsArm p 252 4 .none,cpu .bind .windowsArm p 256 4 .none,cpu .bind .windowsArm p 260 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨61,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨62,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op529fffe1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨63,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 4098 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52820042_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨64,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨65,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52800084_eq _ t4]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 4194304
    rw [ptr];exact value

theorem args_send_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 268 r (some fd))
    (value : intAt u.mem (optPtr .windowsArm p) = 4194304) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 268 4 .none,cpu .bind .windowsArm p 272 4 .none,cpu .bind .windowsArm p 276 4 .none,cpu .bind .windowsArm p 280 4 .none,cpu .bind .windowsArm p 284 4 .none] t ∧
      Positioned .windows p s t 288 r (some fd) ∧
      intAt t.mem (optPtr .windowsArm p) = 4194304 ∧
      Arguments .windowsArm p (.api 1) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.buffer .windows fd false)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .windowsArm := h.sp
  have ptr : u.sp+136 = optPtr .windowsArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsArm) (optPtr .windowsArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 268 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 268,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op529fffe1 t1
  have pc1 : t1.pc = plus p.entry 272 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) = ⟨plus p.entry 272,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op52820022 t2
  have pc2 : t2.pc = plus p.entry 276 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 2) 4097 0) = ⟨plus p.entry 276,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910223e3 t3
  have pc3 : t3.pc = plus p.entry 280 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) = ⟨plus p.entry 280,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op52800084 t4
  have pc4 : t4.pc = plus p.entry 284 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W32 .MOVZ (.gpr 4) 4 0) = ⟨plus p.entry 284,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 288 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 268 4 .none,cpu .bind .windowsArm p 272 4 .none,cpu .bind .windowsArm p 276 4 .none,cpu .bind .windowsArm p 280 4 .none,cpu .bind .windowsArm p 284 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨67,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨68,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 65535 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op529fffe1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨69,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 4097 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52820022_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨70,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 3) .sp 136 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910223e3_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨71,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 4) 4 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op52800084_eq _ t4]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨rfl,h.handle fd rfl,rfl,rfl,⟨ptr,?_,?_⟩,rfl⟩
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 4194304
    rw [ptr];exact value

theorem args_ioctl_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 148 r (some fd)) (a0 : reg u 0 = fd)
    (value : intAt u.mem (optPtr .windowsArm p) = 1) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 148 4 .none,cpu .bind .windowsArm p 152 4 .none,cpu .bind .windowsArm p 156 4 .none] t ∧
      Positioned .windows p s t 160 r (some fd) ∧
      intAt t.mem (optPtr .windowsArm p) = 1 ∧
      Arguments .windowsArm p (.api 6) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.ioctl fd 0x8004667e 1)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .windowsArm := h.sp
  have ptr : u.sp+136 = optPtr .windowsArm p := by rw [sp];rfl
  have room : inside (p.stack .bind .windowsArm) (optPtr .windowsArm p) 4 :=
    g.room 136 4 (by decide) (by decide)
  let t1 := op528ccfc1 u
  have pc0 : u.pc = plus p.entry 148 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 1) 26238 0) = ⟨plus p.entry 148,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op72b00081 t1
  have pc1 : t1.pc = plus p.entry 152 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVK (.gpr 1) 32772 16) = ⟨plus p.entry 152,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910223e2 t2
  have pc2 : t2.pc = plus p.entry 156 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 136 false) = ⟨plus p.entry 156,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 160 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 148 4 .none,cpu .bind .windowsArm p 152 4 .none,cpu .bind .windowsArm p 156 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨37,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 26238 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op528ccfc1_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨38,by decide⟩
      (.moveWide .W32 .MOVK (.gpr 1) 32772 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op72b00081_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨39,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 136 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910223e2_eq _ t2]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,
    value,?_⟩
  refine ⟨rfl,rfl,a0,?_,ptr,?_,?_⟩
  · change (((26238#32 &&& ~~~(65535#32 <<< 16)) ||| (32772#32 <<< 16))).setWidth 64 =
      0x8004667e#64
    decide
  · change inside _ (u.sp+136) 4
    rw [ptr];exact room
  · change intAt u.mem (u.sp+136) = 1
    rw [ptr];exact value


end Quic.ShellUDP.Bind.ARM64.BindProof
