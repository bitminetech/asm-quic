import Proofs.QuicShellBindARM64SocketArgs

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

theorem linuxTest (x : Word) :
    ConditionHolds .CS (AddWithCarry64 x 4095 false).2 = decide (2^64-4095 ≤ x.toNat) := by
  change (0#65 + (4095#65 + x.setWidth 65)).msb = _
  rw [BitVec.msb_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.toNat_add,BitVec.toNat_setWidth]
  omega

theorem winTest (x : Word) :
    ConditionHolds .EQ (AddWithCarry64 x 1 false).2 = decide (x = -1) := by
  change (((0#65 + (1#65 + x.setWidth 65)).setWidth 64) == 0#64) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_add,
    BitVec.toNat_setWidth,BitVec.toNat_neg,BitVec.toNat_ofNat,BitVec.toNat_one,BitVec.toNat_zero,
    show (1 : BitVec 64).toNat = 1 by rfl]
  omega

theorem socketResult_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Resumed .linux p s u 120 r none env
      (.provider (ShellBind.socket .linux w.address.family)))
    (bad : Bool) (test : decide (env.socket = none) = bad) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 120 4 .none,cpu .bind .linuxArm p 124 4 .none] t ∧
      Positioned .linux p s t (if bad then 416 else 128) r none ∧
      socketReturned .linux (reg t 0) env.socket := by
  have returned : socketReturned .linux (reg u 0) env.socket := h.returned
  have failed := socketFailed grants returned
  let t1 := opb13ffc1f u
  have pc0 : u.pc = plus p.entry 120 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) = ⟨plus p.entry 120,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 124 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 120 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨30,by decide⟩
      (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb13ffc1f_eq _ u]
    exact .nil _
  have cond : ConditionHolds .CS t1.pstate = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change ConditionHolds .CS (AddWithCarry64 (reg u 0) 4095 false).2 = true ↔ _
    rw [linuxTest,decide_eq_true_eq]
    exact failed
  let jump := {t1 with pc := plus p.entry (if bad then 416 else 128)}
  have moved : op54000922 t1 = jump := by
    unfold op54000922
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxArm p 124 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 292) = ⟨plus p.entry 124,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨31,by decide⟩
      (.bCond .CS 292) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000922_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,rfl⟩,returned⟩

theorem saveHandle_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 128 r none)
    (got : socketReturned .linux (reg u 0) (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u (savedPlan p .linuxArm) t ∧
      Positioned .linux p s t 132 r (some fd) := by
  let t1 := opaa0003f6 u
  have pc0 : u.pc = plus p.entry 128 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 128,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 132 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 128 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨32,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0003f6_eq _ u]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,?_,h.draft⟩,loc⟩⟩
  intro v hv
  cases hv
  exact got

theorem socketResult_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Resumed .macos p s u 112 r none env
      (.provider (ShellBind.socket .macos w.address.family)))
    (bad : Bool) (test : decide (env.socket = none) = bad) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 112 4 .none] t ∧
      Positioned .macos p s t (if bad then 460 else 116) r none ∧
      socketReturned .macos (reg t 0) env.socket := by
  have returned : socketReturned .macos (reg u 0) env.socket := h.returned
  have failed := socketFailed grants returned
  have loc := h.here
  have cond : ((reg u 0).setWidth 32).getLsbD 31 = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact failed
  let jump := {u with pc := plus p.entry (if bad then 460 else 116)}
  have moved : op37f80ae0 u = jump := by
    unfold op37f80ae0
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 112 4 .none] jump := by
    have ev : observe u (.tbz .W32 true (.gpr 0) 31 348) = ⟨plus p.entry 112,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨28,by decide⟩
      (.tbz .W32 true (.gpr 0) 31 348) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op37f80ae0_eq _ u,moved]
    exact .nil _
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,rfl⟩,returned⟩

theorem saveHandle_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 116 r none)
    (got : socketReturned .macos (reg u 0) (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u (savedPlan p .macosArm) t ∧
      Positioned .macos p s t 120 r (some fd) := by
  let t1 := op2a0003f6 u
  have pc0 : u.pc = plus p.entry 116 := h.here
  have ev0 : observe u (.logicalShift .W32 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 116,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 120 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 116 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨29,by decide⟩
      (.logicalShift .W32 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op2a0003f6_eq _ u]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,?_,h.draft⟩,loc⟩⟩
  intro v hv
  cases hv
  exact got

theorem socketResult_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Resumed .windows p s u 128 r none env
      (.provider (ShellBind.socket .windows w.address.family)))
    (bad : Bool) (test : decide (env.socket = none) = bad) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 128 4 .none,cpu .bind .windowsArm p 132 4 .none] t ∧
      Positioned .windows p s t (if bad then 440 else 136) r none ∧
      socketReturned .windows (reg t 0) env.socket := by
  have returned : socketReturned .windows (reg u 0) env.socket := h.returned
  have failed := socketFailed grants returned
  let t1 := opb100041f u
  have pc0 : u.pc = plus p.entry 128 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADDS .xzr (.gpr 0) 1 false) = ⟨plus p.entry 128,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 132 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 128 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨32,by decide⟩
      (.addSubImm .W64 .ADDS .xzr (.gpr 0) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb100041f_eq _ u]
    exact .nil _
  have cond : ConditionHolds .EQ t1.pstate = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change ConditionHolds .EQ (AddWithCarry64 (reg u 0) 1 false).2 = true ↔ _
    rw [winTest,decide_eq_true_eq]
    exact failed
  let jump := {t1 with pc := plus p.entry (if bad then 440 else 136)}
  have moved : op540009a0 t1 = jump := by
    unfold op540009a0
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsArm p 132 4 .none] jump := by
    have ev : observe t1 (.bCond .EQ 308) = ⟨plus p.entry 132,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨33,by decide⟩
      (.bCond .EQ 308) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op540009a0_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,rfl⟩,returned⟩

theorem saveHandle_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 136 r none)
    (got : socketReturned .windows (reg u 0) (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u (savedPlan p .windowsArm) t ∧
      Positioned .windows p s t 140 r (some fd) ∧ reg t 0 = fd := by
  let t1 := opaa0003f6 u
  have pc0 : u.pc = plus p.entry 136 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 136,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 140 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 136 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨34,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 0) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa0003f6_eq _ u]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,?_,h.draft⟩,loc⟩,got⟩
  intro v hv
  cases hv
  exact got

end Quic.ShellUDP.Bind.ARM64.BindProof
