import Proofs.QuicShellBindARM64Params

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

theorem linuxFailure {code : Word} (allowed : ShellClose.Allowed .linux code) :
    2^64-4095 ≤ code.toNat ↔ code.setWidth 32 ≠ 0 := by
  rw [Ne,← linuxSuccess allowed]
  change code = 0 ∨ 2^64 - 4095 ≤ code.toNat at allowed
  constructor
  · rintro ge rfl;contradiction
  · exact fun h => allowed.resolve_left h

theorem test_attach_linux {l : Load .linuxArm} {r : Report} {d : Option Word} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 284 r d) (code : Word)
    (allowed : ShellClose.Allowed .linux code) (value : nativeInt .linux (reg u 0) code) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 284 4 .none,cpu .bind .linuxArm p 288 4 .none] t ∧
      Positioned .linux p s t (if code.setWidth 32 ≠ 0 then 396 else 292) r d ∧ t.mem = u.mem := by
  let t1 := opb13ffc1f u
  have pc0 : u.pc = plus p.entry 284 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) = ⟨plus p.entry 284,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 288 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 284 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨71,by decide⟩
      (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb13ffc1f_eq _ u]
    exact .nil _
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have failed : 2^64-4095 ≤ (reg u 0).toNat ↔ code.setWidth 32 ≠ 0 := by
    rw [show reg u 0 = code from value];exact linuxFailure allowed
  have cond : ConditionHolds .CS t1.pstate = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change ConditionHolds .CS (AddWithCarry64 (reg u 0) 4095 false).2 = true ↔ _
    rw [linuxTest,decide_eq_true_eq]
    exact failed
  let jump := {t1 with pc := plus p.entry (if bad then 396 else 292)}
  have moved : op54000362 t1 = jump := by
    unfold op54000362
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxArm p 288 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 108) = ⟨plus p.entry 288,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨72,by decide⟩
      (.bCond .CS 108) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000362_eq _ t1,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code.setWidth 32 ≠ 0 then 396 else 292) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_name_linux {l : Load .linuxArm} {r : Report} {d : Option Word} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 320 r d) (code : Word)
    (allowed : ShellClose.Allowed .linux code) (value : nativeInt .linux (reg u 0) code) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 320 4 .none,cpu .bind .linuxArm p 324 4 .none] t ∧
      Positioned .linux p s t (if code.setWidth 32 ≠ 0 then 396 else 328) r d ∧ t.mem = u.mem := by
  let t1 := opb13ffc1f u
  have pc0 : u.pc = plus p.entry 320 := h.here
  have ev0 : observe u (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) = ⟨plus p.entry 320,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 324 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 320 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨80,by decide⟩
      (.addSubImm .W64 .ADDS .xzr (.gpr 0) 4095 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb13ffc1f_eq _ u]
    exact .nil _
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have failed : 2^64-4095 ≤ (reg u 0).toNat ↔ code.setWidth 32 ≠ 0 := by
    rw [show reg u 0 = code from value];exact linuxFailure allowed
  have cond : ConditionHolds .CS t1.pstate = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change ConditionHolds .CS (AddWithCarry64 (reg u 0) 4095 false).2 = true ↔ _
    rw [linuxTest,decide_eq_true_eq]
    exact failed
  let jump := {t1 with pc := plus p.entry (if bad then 396 else 328)}
  have moved : op54000242 t1 = jump := by
    unfold op54000242
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxArm p 324 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 72) = ⟨plus p.entry 324,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨81,by decide⟩
      (.bCond .CS 72) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000242_eq _ t1,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code.setWidth 32 ≠ 0 then 396 else 328) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


theorem macFailure {code : Word} (allowed : ShellClose.Allowed .macos code) :
    (code.setWidth 32).msb = decide (code.setWidth 32 ≠ 0) := by
  change code.setWidth 32 = 0 ∨ code.setWidth 32 = -1 at allowed
  rcases allowed with h|h <;> rw [h] <;> decide

theorem test_attach_macos {l : Load .macosArm} {r : Report} {d : Option Word} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 344 r d) (code : Word)
    (allowed : ShellClose.Allowed .macos code) (value : nativeInt .macos (reg u 0) code) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 344 4 .none] t ∧
      Positioned .macos p s t (if code.setWidth 32 ≠ 0 then 444 else 348) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have cond : ((reg u 0).setWidth 32).getLsbD 31 = bad := by
    rw [value.low,← test,← macFailure allowed,BitVec.msb_eq_getLsbD_last]
  let jump := {u with pc := plus p.entry (if bad then 444 else 348)}
  have moved : op37f80320 u = jump := by
    unfold op37f80320
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 344 4 .none] jump := by
    have ev : observe u (.tbz .W32 true (.gpr 0) 31 100) = ⟨plus p.entry 344,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨86,by decide⟩
      (.tbz .W32 true (.gpr 0) 31 100) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op37f80320_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code.setWidth 32 ≠ 0 then 444 else 348) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_name_macos {l : Load .macosArm} {r : Report} {d : Option Word} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 372 r d) (code : Word)
    (allowed : ShellClose.Allowed .macos code) (value : nativeInt .macos (reg u 0) code) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 372 4 .none] t ∧
      Positioned .macos p s t (if code.setWidth 32 ≠ 0 then 444 else 376) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have cond : ((reg u 0).setWidth 32).getLsbD 31 = bad := by
    rw [value.low,← test,← macFailure allowed,BitVec.msb_eq_getLsbD_last]
  let jump := {u with pc := plus p.entry (if bad then 444 else 376)}
  have moved : op37f80240 u = jump := by
    unfold op37f80240
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 372 4 .none] jump := by
    have ev : observe u (.tbz .W32 true (.gpr 0) 31 72) = ⟨plus p.entry 372,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨93,by decide⟩
      (.tbz .W32 true (.gpr 0) 31 72) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op37f80240_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code.setWidth 32 ≠ 0 then 444 else 376) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


end Quic.ShellUDP.Bind.ARM64.BindProof
