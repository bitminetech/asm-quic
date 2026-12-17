import Proofs.QuicShellClockX86Native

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

theorem lowResult (v : Val) : Value.trunc .d v = (v.setWidth 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (v &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change v.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega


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
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,lowResult,BitVec.zeroExtend,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  exact congrArg Bool.not (extend32 _)

theorem test_macos_0_error {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 27)
    (status : (u.regs.rax = 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.monoTestPlan p .macosX86) t ∧
      Active .macos p s t ∧ t.rip = plus p.entry 99 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 27 := atPC
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 27,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 30 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 30 := next0
  have ev1 : observe t1 ⟨.jcc .e 67, 2⟩ = ⟨plus p.entry 30,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.e.eval t1.flags) = true := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = true
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let t2 : Cpu := {t1 with rip := plus p.entry 99}
  have take1 : op7443 t1 = t2 := by
    unfold op7443
    rw [test1,pc1]
    have valid : canonical (plus p.entry 99) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 99) (w := 1)
        (by change _ ≤ (image .clock .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 30+2+67 = plus p.entry 99 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 99 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 27 3 .none,cpu .clock .macosX86 p 30 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 27 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 30 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 67, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7443_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

theorem test_macos_0_success {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 27)
    (status : (u.regs.rax ≠ 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.monoTestPlan p .macosX86) t ∧
      Active .macos p s t ∧ t.rip = plus p.entry 32 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 27 := atPC
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 27,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 30 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 30 := next0
  have ev1 : observe t1 ⟨.jcc .e 67, 2⟩ = ⟨plus p.entry 30,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.e.eval t1.flags) = false := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = false
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let t2 : Cpu := {t1 with rip := plus p.entry 32}
  have take1 : op7443 t1 = t2 := by
    unfold op7443
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 32 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 27 3 .none,cpu .clock .macosX86 p 30 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 27 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 30 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 67, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7443_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

theorem test_macos_1_error {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 55)
    (status : (u.regs.rax = 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.wallTestPlan p .macosX86) t ∧
      Active .macos p s t ∧ t.rip = plus p.entry 99 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 55 := atPC
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 55,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 58 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 58 := next0
  have ev1 : observe t1 ⟨.jcc .e 39, 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.e.eval t1.flags) = true := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = true
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let t2 : Cpu := {t1 with rip := plus p.entry 99}
  have take1 : op7427 t1 = t2 := by
    unfold op7427
    rw [test1,pc1]
    have valid : canonical (plus p.entry 99) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 99) (w := 1)
        (by change _ ≤ (image .clock .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 58+2+39 = plus p.entry 99 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 99 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 55 3 .none,cpu .clock .macosX86 p 58 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 55 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 58 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 39, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7427_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

theorem test_macos_1_success {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 55)
    (status : (u.regs.rax ≠ 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.wallTestPlan p .macosX86) t ∧
      Active .macos p s t ∧ t.rip = plus p.entry 60 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 55 := atPC
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 55,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 58 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 58 := next0
  have ev1 : observe t1 ⟨.jcc .e 39, 2⟩ = ⟨plus p.entry 58,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.e.eval t1.flags) = false := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = false
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let t2 : Cpu := {t1 with rip := plus p.entry 60}
  have take1 : op7427 t1 = t2 := by
    unfold op7427
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 60 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 55 3 .none,cpu .clock .macosX86 p 58 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 55 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 58 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 39, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7427_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

theorem test_macos_2_error {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 88)
    (status : ((u.regs.rax).setWidth 32 ≠ 0#32)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.checkPlan p .macosX86) t ∧
      Active .macos p s t ∧ t.rip = plus p.entry 99 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 88 := atPC
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 88,2,[]⟩ := by simp only [observe,pc0]
  let t1 := op85c0 u
  have next0 : t1.rip = plus p.entry 90 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 90 := next0
  have ev1 : observe t1 ⟨.jcc .ne 7, 2⟩ = ⟨plus p.entry 90,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ne.eval t1.flags) = true := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = true
    rw [testStatus];simp [status]
  let t2 : Cpu := {t1 with rip := plus p.entry 99}
  have take1 : op7507 t1 = t2 := by
    unfold op7507
    rw [test1,pc1]
    have valid : canonical (plus p.entry 99) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 99) (w := 1)
        (by change _ ≤ (image .clock .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 90+2+7 = plus p.entry 99 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 99 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 88 2 .none,cpu .clock .macosX86 p 90 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 88 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 90 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 7, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7507_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

theorem test_macos_2_success {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.rip = plus p.entry 88)
    (status : ((u.regs.rax).setWidth 32 = 0#32)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.checkPlan p .macosX86) t ∧
      Active .macos p s t ∧ t.rip = plus p.entry 92 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 88 := atPC
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 88,2,[]⟩ := by simp only [observe,pc0]
  let t1 := op85c0 u
  have next0 : t1.rip = plus p.entry 90 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 90 := next0
  have ev1 : observe t1 ⟨.jcc .ne 7, 2⟩ = ⟨plus p.entry 90,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ne.eval t1.flags) = false := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = false
    rw [testStatus];simp [status]
  let t2 : Cpu := {t1 with rip := plus p.entry 92}
  have take1 : op7507 t1 = t2 := by
    unfold op7507
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 92 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 88 2 .none,cpu .clock .macosX86 p 90 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 88 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 90 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 7, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7507_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

theorem test_windows_2_error {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.rip = plus p.entry 90)
    (status : ((u.regs.rax).setWidth 32 ≠ 0#32)) :
    ∃ t, Segment (engine .windows p) p.ret u (Clock.checkPlan p .windowsX86) t ∧
      Active .windows p s t ∧ t.rip = plus p.entry 101 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 90 := atPC
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 90,2,[]⟩ := by simp only [observe,pc0]
  let t1 := op85c0 u
  have next0 : t1.rip = plus p.entry 92 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 92 := next0
  have ev1 : observe t1 ⟨.jcc .ne 7, 2⟩ = ⟨plus p.entry 92,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ne.eval t1.flags) = true := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = true
    rw [testStatus];simp [status]
  let t2 : Cpu := {t1 with rip := plus p.entry 101}
  have take1 : op7507 t1 = t2 := by
    unfold op7507
    rw [test1,pc1]
    have valid : canonical (plus p.entry 101) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 101) (w := 1)
        (by change _ ≤ (image .clock .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 92+2+7 = plus p.entry 101 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 101 := rfl
  have run : Segment (engine .windows p) p.ret u [cpu .clock .windowsX86 p 90 2 .none,cpu .clock .windowsX86 p 92 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 90 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 92 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 7, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7507_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

theorem test_windows_2_success {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.rip = plus p.entry 90)
    (status : ((u.regs.rax).setWidth 32 = 0#32)) :
    ∃ t, Segment (engine .windows p) p.ret u (Clock.checkPlan p .windowsX86) t ∧
      Active .windows p s t ∧ t.rip = plus p.entry 94 ∧ t.mem = u.mem ∧ t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 90 := atPC
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 90,2,[]⟩ := by simp only [observe,pc0]
  let t1 := op85c0 u
  have next0 : t1.rip = plus p.entry 92 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 92 := next0
  have ev1 : observe t1 ⟨.jcc .ne 7, 2⟩ = ⟨plus p.entry 92,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ne.eval t1.flags) = false := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = false
    rw [testStatus];simp [status]
  let t2 : Cpu := {t1 with rip := plus p.entry 94}
  have take1 : op7507 t1 = t2 := by
    unfold op7507
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 94 := rfl
  have run : Segment (engine .windows p) p.ret u [cpu .clock .windowsX86 p 90 2 .none,cpu .clock .windowsX86 p 92 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 90 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 92 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 7, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7507_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl,rfl⟩

end Quic.ShellTime.X86_64
