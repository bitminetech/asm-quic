import Proofs.QuicShellBindX86Params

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

theorem linuxFailure {code : Word} (allowed : ShellClose.Allowed .linux code) :
    2^64-4095 ≤ code.toNat ↔ code.setWidth 32 ≠ 0 := by
  rw [Ne,← linuxSuccess allowed]
  change code = 0 ∨ 2^64 - 4095 ≤ code.toNat at allowed
  constructor
  · rintro ge rfl;contradiction
  · exact fun h => allowed.resolve_left h

theorem test_attach_linux {l : Load .linuxX86} {r : Report} {d : Option Word} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 280 r d) (code : Word)
    (allowed : ShellClose.Allowed .linux code) (value : nativeInt .linux (u.regs.rax) code) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 280 6 .none,cpu .bind .linuxX86 p 286 2 .none] t ∧
      Positioned .linux p s t (if code.setWidth 32 ≠ 0 then 388 else 288) r d ∧ t.mem = u.mem := by
  let t1 := op483d01f0ffff u
  have pc0 : u.rip = plus p.entry 280 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 280,6,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 286 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 280 6 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 280 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    exact .nil _
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have failed : 2^64-4095 ≤ u.regs.rax.toNat ↔ code.setWidth 32 ≠ 0 := by
    rw [show u.regs.rax = code from value];exact linuxFailure allowed
  have cond : Cc.ae.eval t1.flags = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = true ↔ _
    rw [testAE,decide_eq_true_eq]
    exact failed
  let jump := {t1 with rip := plus p.entry (if bad then 388 else 288)}
  have moved : op7364 t1 = jump := by
    unfold op7364
    rw [cond,loc]
    have valid : canonical (plus p.entry 388) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 388) (w := 1)
        (by change _ ≤ (image .bind .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 286+2+(100) = plus p.entry 388 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxX86 p 286 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 100, 2⟩ = ⟨plus p.entry 286,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 286 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 100, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7364_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code.setWidth 32 ≠ 0 then 388 else 288) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_name_linux {l : Load .linuxX86} {r : Report} {d : Option Word} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 315 r d) (code : Word)
    (allowed : ShellClose.Allowed .linux code) (value : nativeInt .linux (u.regs.rax) code) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 315 6 .none,cpu .bind .linuxX86 p 321 2 .none] t ∧
      Positioned .linux p s t (if code.setWidth 32 ≠ 0 then 388 else 323) r d ∧ t.mem = u.mem := by
  let t1 := op483d01f0ffff u
  have pc0 : u.rip = plus p.entry 315 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 315,6,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 321 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 315 6 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 315 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    exact .nil _
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have failed : 2^64-4095 ≤ u.regs.rax.toNat ↔ code.setWidth 32 ≠ 0 := by
    rw [show u.regs.rax = code from value];exact linuxFailure allowed
  have cond : Cc.ae.eval t1.flags = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = true ↔ _
    rw [testAE,decide_eq_true_eq]
    exact failed
  let jump := {t1 with rip := plus p.entry (if bad then 388 else 323)}
  have moved : op7341 t1 = jump := by
    unfold op7341
    rw [cond,loc]
    have valid : canonical (plus p.entry 388) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 388) (w := 1)
        (by change _ ≤ (image .bind .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 321+2+(65) = plus p.entry 388 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxX86 p 321 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 65, 2⟩ = ⟨plus p.entry 321,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 321 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 65, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7341_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code.setWidth 32 ≠ 0 then 388 else 323) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


theorem macFailure {code : Word} (allowed : ShellClose.Allowed .macos code) :
    (code.setWidth 32).msb = decide (code.setWidth 32 ≠ 0) := by
  change code.setWidth 32 = 0 ∨ code.setWidth 32 = -1 at allowed
  rcases allowed with h|h <;> rw [h] <;> decide

theorem test_attach_macos {l : Load .macosX86} {r : Report} {d : Option Word} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 375 r d) (code : Word)
    (allowed : ShellClose.Allowed .macos code) (value : nativeInt .macos (u.regs.rax) code) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 375 2 .none,cpu .bind .macosX86 p 377 2 .none] t ∧
      Positioned .macos p s t (if code.setWidth 32 ≠ 0 then 473 else 379) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 375 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 375,2,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 377 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 375 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 375 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have cond : Cc.s.eval t1.flags = bad := by
    change Cc.s.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [macTest,value.low,macFailure allowed,test]
  let jump := {t1 with rip := plus p.entry (if bad then 473 else 379)}
  have moved : op785e t1 = jump := by
    unfold op785e
    rw [cond,loc]
    have valid : canonical (plus p.entry 473) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 473) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 377+2+(94) = plus p.entry 473 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 377 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .s 94, 2⟩ = ⟨plus p.entry 377,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 377 2 (by decide) (by decide) (by decide)
      ⟨.jcc .s 94, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op785e_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code.setWidth 32 ≠ 0 then 473 else 379) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem test_name_macos {l : Load .macosX86} {r : Report} {d : Option Word} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 404 r d) (code : Word)
    (allowed : ShellClose.Allowed .macos code) (value : nativeInt .macos (u.regs.rax) code) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 404 2 .none,cpu .bind .macosX86 p 406 2 .none] t ∧
      Positioned .macos p s t (if code.setWidth 32 ≠ 0 then 473 else 408) r d ∧ t.mem = u.mem := by
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 404 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 404,2,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 406 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 404 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 404 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  generalize test : decide (code.setWidth 32 ≠ 0) = bad
  have cond : Cc.s.eval t1.flags = bad := by
    change Cc.s.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = _
    rw [macTest,value.low,macFailure allowed,test]
  let jump := {t1 with rip := plus p.entry (if bad then 473 else 408)}
  have moved : op7841 t1 = jump := by
    unfold op7841
    rw [cond,loc]
    have valid : canonical (plus p.entry 473) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 473) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 406+2+(65) = plus p.entry 473 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 406 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .s 65, 2⟩ = ⟨plus p.entry 406,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 406 2 (by decide) (by decide) (by decide)
      ⟨.jcc .s 65, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7841_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code.setWidth 32 ≠ 0 then 473 else 408) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩


end Quic.ShellUDP.Bind.X86_64.BindProof
