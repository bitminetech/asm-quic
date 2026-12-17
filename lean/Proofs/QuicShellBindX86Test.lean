import Proofs.QuicShellBindX86Buffer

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

theorem testStatus (x : Word) (b : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .d (Value.trunc .d x) b f) = (!(x.setWidth 32 == 0#32)) := by
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncD,BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  exact congrArg Bool.not (extend32 _)

theorem test_only_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 166 r d) (code : BitVec 32)
    (value : (u.regs.rax).setWidth 32 = code) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 166 2 .none,cpu .bind .linuxX86 p 168 6 .none] t ∧
      Positioned .linux p s t (if code ≠ 0 then 388 else 174) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 166 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 166,2,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 168 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 166 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 166 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with rip := plus p.entry (if bad then 388 else 174)}
  have moved : op0f85d6000000 t1 = jump := by
    unfold op0f85d6000000
    rw [cond,loc]
    have valid : canonical (plus p.entry 388) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 388) (w := 1)
        (by change _ ≤ (image .bind .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 168+6+(214) = plus p.entry 388 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxX86 p 168 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 214, 6⟩ = ⟨plus p.entry 168,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 168 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 214, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f85d6000000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 388 else 174) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


theorem test_only_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 268 r d) (code : BitVec 32)
    (value : (u.regs.rax).setWidth 32 = code) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 268 2 .none,cpu .bind .macosX86 p 270 6 .none] t ∧
      Positioned .macos p s t (if code ≠ 0 then 473 else 276) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 268 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 268,2,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 270 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 268 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 268 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with rip := plus p.entry (if bad then 473 else 276)}
  have moved : op0f85c5000000 t1 = jump := by
    unfold op0f85c5000000
    rw [cond,loc]
    have valid : canonical (plus p.entry 473) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 473) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 270+6+(197) = plus p.entry 473 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 270 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 197, 6⟩ = ⟨plus p.entry 270,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 270 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 197, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f85c5000000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 473 else 276) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


theorem test_only_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 244 r d) (code : BitVec 32)
    (value : (u.regs.rax).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 244 2 .none,cpu .bind .windowsX86 p 246 6 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 463 else 252) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 244 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 244,2,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 246 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 244 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 244 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with rip := plus p.entry (if bad then 463 else 252)}
  have moved : op0f85d3000000 t1 = jump := by
    unfold op0f85d3000000
    rw [cond,loc]
    have valid : canonical (plus p.entry 463) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 463) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 246+6+(211) = plus p.entry 463 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 246 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 211, 6⟩ = ⟨plus p.entry 246,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 246 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 211, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f85d3000000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 463 else 252) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_ioctl_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 168 r d) (code : BitVec 32)
    (value : (u.regs.rax).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 168 2 .none,cpu .bind .windowsX86 p 170 6 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 463 else 176) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 168 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 168,2,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 170 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 168 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 168 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with rip := plus p.entry (if bad then 463 else 176)}
  have moved : op0f851f010000 t1 = jump := by
    unfold op0f851f010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 463) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 463) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 170+6+(287) = plus p.entry 463 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 170 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 287, 6⟩ = ⟨plus p.entry 170,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 170 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 287, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f851f010000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 463 else 176) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_startup_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 78 r d) (code : BitVec 32)
    (value : (u.regs.rax).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 78 2 .none,cpu .bind .windowsX86 p 80 6 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 491 else 86) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 78 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 78,2,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 80 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 78 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 78 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with rip := plus p.entry (if bad then 491 else 86)}
  have moved : op0f8595010000 t1 = jump := by
    unfold op0f8595010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 491) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 491) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 80+6+(405) = plus p.entry 491 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 80 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 405, 6⟩ = ⟨plus p.entry 80,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 80 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 405, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8595010000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 491 else 86) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_attach_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 362 r d) (code : BitVec 32)
    (value : (u.regs.rax).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 362 2 .none,cpu .bind .windowsX86 p 364 2 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 463 else 366) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 362 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 362,2,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 364 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 362 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 362 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with rip := plus p.entry (if bad then 463 else 366)}
  have moved : op7561 t1 = jump := by
    unfold op7561
    rw [cond,loc]
    have valid : canonical (plus p.entry 463) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 463) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 364+2+(97) = plus p.entry 463 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 364 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 97, 2⟩ = ⟨plus p.entry 364,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 364 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 97, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7561_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 463 else 366) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_name_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 392 r d) (code : BitVec 32)
    (value : (u.regs.rax).setWidth 32 = code) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 392 2 .none,cpu .bind .windowsX86 p 394 2 .none] t ∧
      Positioned .windows p s t (if code ≠ 0 then 463 else 396) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 392 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 392,2,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 394 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 392 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 392 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [testStatus,value,← test]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with rip := plus p.entry (if bad then 463 else 396)}
  have moved : op7543 t1 = jump := by
    unfold op7543
    rw [cond,loc]
    have valid : canonical (plus p.entry 463) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 463) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 394+2+(67) = plus p.entry 463 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 394 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 67, 2⟩ = ⟨plus p.entry 394,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 394 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 67, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7543_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 463 else 396) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


end Quic.ShellUDP.Bind.X86_64.BindProof
