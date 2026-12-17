import Proofs.QuicShellBindARM64Buffer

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
variable {r : Report} {d : Option Word}

theorem extend32 (v : BitVec 32) :
    (v.setWidth 64 == 0#64) = (v == 0#32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro eq
    have hz := congrArg (BitVec.setWidth 32) eq
    rw [BitVec.setWidth_setWidth_of_le _ (by decide)] at hz
    simpa using hz
  · intro eq;rw [eq];rfl

theorem testStatus (x : Word) :
    (((x.setWidth 32).setWidth 64 == 0#64) != true) = (!(x.setWidth 32 == 0#32)) := by
  rw [extend32]
  cases (x.setWidth 32 == 0#32) <;> rfl

theorem test_only_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 180 r d) (code : BitVec 32)
    (value : (reg u 0).setWidth 32 = code) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 180 4 .none] t ∧
      Positioned .linux p s t (if code ≠ 0 then 396 else 184) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code ≠ 0) = bad
  have cond : ((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true) = bad := by
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {u with pc := plus p.entry (if bad then 396 else 184)}
  have moved : op350006c0 u = jump := by
    unfold op350006c0
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 180 4 .none] jump := by
    have ev : observe u (.cbz .W32 true (.gpr 0) 216) = ⟨plus p.entry 180,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨45,by decide⟩
      (.cbz .W32 true (.gpr 0) 216) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op350006c0_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 396 else 184) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


theorem test_only_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 248 r d) (code : BitVec 32)
    (value : (reg u 0).setWidth 32 = code) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 248 4 .none] t ∧
      Positioned .macos p s t (if code ≠ 0 then 444 else 252) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code ≠ 0) = bad
  have cond : ((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true) = bad := by
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {u with pc := plus p.entry (if bad then 444 else 252)}
  have moved : op35000620 u = jump := by
    unfold op35000620
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 248 4 .none] jump := by
    have ev : observe u (.cbz .W32 true (.gpr 0) 196) = ⟨plus p.entry 248,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨62,by decide⟩
      (.cbz .W32 true (.gpr 0) 196) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op35000620_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 444 else 252) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


theorem test_only_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 228 r d) (code : BitVec 32)
    (value : (reg u 0).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 228 4 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 424 else 232) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code ≠ 0) = bad
  have cond : ((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true) = bad := by
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {u with pc := plus p.entry (if bad then 424 else 232)}
  have moved : op35000620 u = jump := by
    unfold op35000620
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 228 4 .none] jump := by
    have ev : observe u (.cbz .W32 true (.gpr 0) 196) = ⟨plus p.entry 228,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨57,by decide⟩
      (.cbz .W32 true (.gpr 0) 196) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op35000620_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 424 else 232) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_ioctl_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 164 r d) (code : BitVec 32)
    (value : (reg u 0).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 164 4 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 424 else 168) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code ≠ 0) = bad
  have cond : ((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true) = bad := by
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {u with pc := plus p.entry (if bad then 424 else 168)}
  have moved : op35000820 u = jump := by
    unfold op35000820
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 164 4 .none] jump := by
    have ev : observe u (.cbz .W32 true (.gpr 0) 260) = ⟨plus p.entry 164,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨41,by decide⟩
      (.cbz .W32 true (.gpr 0) 260) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op35000820_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 424 else 168) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_startup_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 84 r d) (code : BitVec 32)
    (value : (reg u 0).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 84 4 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 448 else 88) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code ≠ 0) = bad
  have cond : ((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true) = bad := by
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {u with pc := plus p.entry (if bad then 448 else 88)}
  have moved : op35000b60 u = jump := by
    unfold op35000b60
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 84 4 .none] jump := by
    have ev : observe u (.cbz .W32 true (.gpr 0) 364) = ⟨plus p.entry 84,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨21,by decide⟩
      (.cbz .W32 true (.gpr 0) 364) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op35000b60_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 448 else 88) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_attach_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 324 r d) (code : BitVec 32)
    (value : (reg u 0).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 324 4 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 424 else 328) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code ≠ 0) = bad
  have cond : ((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true) = bad := by
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {u with pc := plus p.entry (if bad then 424 else 328)}
  have moved : op35000320 u = jump := by
    unfold op35000320
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 324 4 .none] jump := by
    have ev : observe u (.cbz .W32 true (.gpr 0) 100) = ⟨plus p.entry 324,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨81,by decide⟩
      (.cbz .W32 true (.gpr 0) 100) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op35000320_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 424 else 328) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_name_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 352 r d) (code : BitVec 32)
    (value : (reg u 0).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 352 4 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 424 else 356) r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : decide (code ≠ 0) = bad
  have cond : ((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true) = bad := by
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {u with pc := plus p.entry (if bad then 424 else 356)}
  have moved : op35000240 u = jump := by
    unfold op35000240
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 352 4 .none] jump := by
    have ev : observe u (.cbz .W32 true (.gpr 0) 72) = ⟨plus p.entry 352,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨88,by decide⟩
      (.cbz .W32 true (.gpr 0) 72) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op35000240_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 424 else 356) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


end Quic.ShellUDP.Bind.ARM64.BindProof
