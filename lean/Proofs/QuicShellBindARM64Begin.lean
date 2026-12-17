import Proofs.QuicShellBindARM64Finish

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

theorem subCs (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem countAt (g : Geometry .bind (profile os) p) (before : Before os p m z) :
    z.read64 (p.arg+8) = m.read64 (p.arg+8) := by
  apply MemoryFrame.read64 before
  exact fun _ hj => g.apart _ (offset_in g.buffer (inside_offset g.buffer (d := 8)
    (w := 8) (show 8+8 ≤ 176 by decide) (by decide)) hj)

structure Begun (os : OS) (p : Key) (s : State) (t : State) (loc : Nat) : Prop
    extends Stable os p s t where
  here : t.pc = plus p.entry loc
  ctx : reg t 19 = p.arg
  input : reg t 20 = p.input
  output : reg t 21 = p.list
  status : reg t 0 = 1
  untouched : Before os p s.mem t.mem

theorem begin_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (full : Bool) (test : decide (4 ≤ w.sockets.length) = full) :
    ∃ t, Segment (engine .linux p env) p.ret s (beginPlan p .linuxArm) t ∧
      Begun .linux p s t (if full then 420 else 56) := by
  obtain ⟨u,first,h,initPC,ctx,peer,out,pristine⟩ := setup_linux (env := env) e
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [ctx,countAt g pristine]
    exact Option.some.inj input.count
  have load : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [ctx,MemoryFrame.readable h.broad]
    exact e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (show 8+8 ≤ 176 by decide) (by decide))
  let t1 := opaa0103f4 u
  have pc0 : u.pc = plus p.entry 32 := initPC
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) = ⟨plus p.entry 32,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opaa0203f5 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) = ⟨plus p.entry 36,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400669 t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .bind .linuxArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact ctx
  let t4 := opd2800020 t3
  have pc3 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 0) 1 0) = ⟨plus p.entry 44,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opf100113f t4
  have pc4 : t4.pc = plus p.entry 48 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false) = ⟨plus p.entry 48,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 52 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 32 4 .none,cpu .bind .linuxArm p 36 4 .none,cpu .bind .linuxArm p 40 4 (.buffer .read 8 8),cpu .bind .linuxArm p 44 4 .none,cpu .bind .linuxArm p 48 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0103f4_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa0203f5_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400669_eq _ t2 load]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨11,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 1 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd2800020_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨12,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf100113f_eq _ t4]
    exact .nil _
  have cond : ConditionHolds .CS t5.pstate = full := by
    change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 19+8)) (~~~4#64) true).2 = full
    rw [subCs,count,← test]
    have size := input.valid.1
    simp only [BitVec.toNat_ofNat,show (4#64).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show w.sockets.length < 2^64 by omega)]
    all_goals rfl
  let jump := {t5 with pc := plus p.entry (if full then 420 else 56)}
  have moved : op54000b82 t5 = jump := by
    unfold op54000b82
    rw [cond,loc]
    cases full <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t5 [cpu .bind .linuxArm p 52 4 .none] jump := by
    have ev : observe t5 (.bCond .CS 368) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨13,by decide⟩
      (.bCond .CS 368) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000b82_eq _ t5,moved]
    exact .nil _
  exact ⟨jump,first.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,ctx,peer,out,rfl,pristine⟩⟩

theorem begin_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (full : Bool) (test : decide (4 ≤ w.sockets.length) = full) :
    ∃ t, Segment (engine .macos p env) p.ret s (beginPlan p .macosArm) t ∧
      Begun .macos p s t (if full then 464 else 56) := by
  obtain ⟨u,first,h,initPC,ctx,peer,out,pristine⟩ := setup_macos (env := env) e
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [ctx,countAt g pristine]
    exact Option.some.inj input.count
  have load : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [ctx,MemoryFrame.readable h.broad]
    exact e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (show 8+8 ≤ 176 by decide) (by decide))
  let t1 := opaa0103f4 u
  have pc0 : u.pc = plus p.entry 32 := initPC
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) = ⟨plus p.entry 32,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opaa0203f5 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) = ⟨plus p.entry 36,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400669 t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .bind .macosArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact ctx
  let t4 := opd2800020 t3
  have pc3 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 0) 1 0) = ⟨plus p.entry 44,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opf100113f t4
  have pc4 : t4.pc = plus p.entry 48 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false) = ⟨plus p.entry 48,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 52 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 32 4 .none,cpu .bind .macosArm p 36 4 .none,cpu .bind .macosArm p 40 4 (.buffer .read 8 8),cpu .bind .macosArm p 44 4 .none,cpu .bind .macosArm p 48 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0103f4_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa0203f5_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400669_eq _ t2 load]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨11,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 1 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd2800020_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨12,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf100113f_eq _ t4]
    exact .nil _
  have cond : ConditionHolds .CS t5.pstate = full := by
    change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 19+8)) (~~~4#64) true).2 = full
    rw [subCs,count,← test]
    have size := input.valid.1
    simp only [BitVec.toNat_ofNat,show (4#64).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show w.sockets.length < 2^64 by omega)]
    all_goals rfl
  let jump := {t5 with pc := plus p.entry (if full then 464 else 56)}
  have moved : op54000ce2 t5 = jump := by
    unfold op54000ce2
    rw [cond,loc]
    cases full <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t5 [cpu .bind .macosArm p 52 4 .none] jump := by
    have ev : observe t5 (.bCond .CS 412) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨13,by decide⟩
      (.bCond .CS 412) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000ce2_eq _ t5,moved]
    exact .nil _
  exact ⟨jump,first.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,ctx,peer,out,rfl,pristine⟩⟩

theorem begin_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (full : Bool) (test : decide (4 ≤ w.sockets.length) = full) :
    ∃ t, Segment (engine .windows p env) p.ret s (beginPlan p .windowsArm) t ∧
      Begun .windows p s t (if full then 452 else 56) := by
  obtain ⟨u,first,h,initPC,ctx,peer,out,pristine⟩ := setup_windows (env := env) e
  have g := e.geometry
  have count : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [ctx,countAt g pristine]
    exact Option.some.inj input.count
  have load : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [ctx,MemoryFrame.readable h.broad]
    exact e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8) (show 8+8 ≤ 176 by decide) (by decide))
  let t1 := opaa0103f4 u
  have pc0 : u.pc = plus p.entry 32 := initPC
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) = ⟨plus p.entry 32,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opaa0203f5 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) = ⟨plus p.entry 36,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400669 t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 40,4,Operand.data .bind .windowsArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact ctx
  let t4 := opd2800020 t3
  have pc3 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 0) 1 0) = ⟨plus p.entry 44,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opf100113f t4
  have pc4 : t4.pc = plus p.entry 48 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false) = ⟨plus p.entry 48,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.pc = plus p.entry 52 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 32 4 .none,cpu .bind .windowsArm p 36 4 .none,cpu .bind .windowsArm p 40 4 (.buffer .read 8 8),cpu .bind .windowsArm p 44 4 .none,cpu .bind .windowsArm p 48 4 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0103f4_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa0203f5_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400669_eq _ t2 load]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨11,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 1 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd2800020_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨12,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf100113f_eq _ t4]
    exact .nil _
  have cond : ConditionHolds .CS t5.pstate = full := by
    change ConditionHolds .CS (AddWithCarry64 (u.mem.read64 (reg u 19+8)) (~~~4#64) true).2 = full
    rw [subCs,count,← test]
    have size := input.valid.1
    simp only [BitVec.toNat_ofNat,show (4#64).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show w.sockets.length < 2^64 by omega)]
    all_goals rfl
  let jump := {t5 with pc := plus p.entry (if full then 452 else 56)}
  have moved : op54000c82 t5 = jump := by
    unfold op54000c82
    rw [cond,loc]
    cases full <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t5 [cpu .bind .windowsArm p 52 4 .none] jump := by
    have ev : observe t5 (.bCond .CS 400) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨13,by decide⟩
      (.bCond .CS 400) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000c82_eq _ t5,moved]
    exact .nil _
  exact ⟨jump,first.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,ctx,peer,out,rfl,pristine⟩⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
