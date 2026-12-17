import Proofs.QuicShellBindX86SocketArgs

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

theorem truncD (x : Word) : Value.trunc .d x = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  change (x &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change x.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.toNat_setWidth]
  omega

theorem macTest (x : Word) (b : Bool) (f : Flags) :
    Cc.s.eval (Flags.logic .d (Value.trunc .d x) b f) = (x.setWidth 32).msb := by
  simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.msb,Value.trunc,
    BitVec.and_assoc,BitVec.and_self]
  change (Value.trunc .d x).getLsbD 31 = _
  rw [truncD]
  simp [BitVec.msb_eq_getLsbD_last]

theorem winTest (x : Word) (f : Flags) :
    Cc.e.eval (Flags.sub .q x (-1) f) = decide (x = -1) := by
  simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem socketResult_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (grants : ShellBind.Allowed .linux w env)
    (h : Resumed .linux p s u 105 r none env
      (.provider (ShellBind.socket .linux w.address.family)))
    (bad : Bool) (test : decide (env.socket = none) = bad) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 105 6 .none,cpu .bind .linuxX86 p 111 6 .none] t ∧
      Positioned .linux p s t (if bad then 408 else 117) r none ∧
      socketReturned .linux t.regs.rax env.socket := by
  have returned : socketReturned .linux (u.regs.rax) env.socket := h.returned
  have failed := socketFailed grants returned
  let t1 := op483d01f0ffff u
  have pc0 : u.rip = plus p.entry 105 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 105,6,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 111 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 105 6 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 105 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    exact .nil _
  have cond : Cc.ae.eval t1.flags = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = true ↔ _
    rw [testAE,decide_eq_true_eq]
    exact failed
  let jump := {t1 with rip := plus p.entry (if bad then 408 else 117)}
  have moved : op0f8323010000 t1 = jump := by
    unfold op0f8323010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 408) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 408) (w := 1)
        (by change _ ≤ (image .bind .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 111+6+(291) = plus p.entry 408 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t1 [cpu .bind .linuxX86 p 111 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 291, 6⟩ = ⟨plus p.entry 111,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 111 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 291, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8323010000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,rfl⟩,returned⟩

theorem saveHandle_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 117 r none)
    (got : socketReturned .linux (u.regs.rax) (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u (savedPlan p .linuxX86) t ∧
      Positioned .linux p s t 120 r (some fd) := by
  let t1 := op4989c5 u
  have pc0 : u.rip = plus p.entry 117 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩ = ⟨plus p.entry 117,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 120 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 117 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 117 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4989c5_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,?_,h.draft⟩,loc⟩⟩
  intro v hv
  cases hv
  exact got

theorem socketResult_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (grants : ShellBind.Allowed .macos w env)
    (h : Resumed .macos p s u 103 r none env
      (.provider (ShellBind.socket .macos w.address.family)))
    (bad : Bool) (test : decide (env.socket = none) = bad) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 103 2 .none,cpu .bind .macosX86 p 105 6 .none] t ∧
      Positioned .macos p s t (if bad then 491 else 111) r none ∧
      socketReturned .macos t.regs.rax env.socket := by
  have returned : socketReturned .macos (u.regs.rax) env.socket := h.returned
  have failed := socketFailed grants returned
  let t1 := op85c0 u
  have pc0 : u.rip = plus p.entry 103 := h.here
  have ev0 : observe u ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 103,2,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 105 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 103 2 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 103 2 (by decide) (by decide) (by decide)
      ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op85c0_eq u h.live]
    exact .nil _
  have cond : Cc.s.eval t1.flags = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change Cc.s.eval (Flags.logic .d (Value.trunc .d u.regs.rax) u.undefBit.1 u.flags) = true ↔ _
    rw [macTest]
    exact failed
  let jump := {t1 with rip := plus p.entry (if bad then 491 else 111)}
  have moved : op0f887c010000 t1 = jump := by
    unfold op0f887c010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 491) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 491) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 105+6+(380) = plus p.entry 491 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 105 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .s 380, 6⟩ = ⟨plus p.entry 105,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 105 6 (by decide) (by decide) (by decide)
      ⟨.jcc .s 380, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f887c010000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,rfl⟩,returned⟩

theorem saveHandle_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 111 r none)
    (got : socketReturned .macos (u.regs.rax) (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u (savedPlan p .macosX86) t ∧
      Positioned .macos p s t 114 r (some fd) := by
  let t1 := op4189c5 u
  have pc0 : u.rip = plus p.entry 111 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .r13) (.reg .rax), 3⟩ = ⟨plus p.entry 111,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 114 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 111 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 111 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r13) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4189c5_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,?_,h.draft⟩,loc⟩⟩
  intro v hv
  cases hv
  change Value.trunc .d u.regs.rax = _
  rw [truncD]
  exact got

theorem socketResult_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (grants : ShellBind.Allowed .windows w env)
    (h : Resumed .windows p s u 129 r none env
      (.provider (ShellBind.socket .windows w.address.family)))
    (bad : Bool) (test : decide (env.socket = none) = bad) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 129 4 .none,cpu .bind .windowsX86 p 133 6 .none] t ∧
      Positioned .windows p s t (if bad then 481 else 139) r none ∧
      socketReturned .windows t.regs.rax env.socket := by
  have returned : socketReturned .windows (u.regs.rax) env.socket := h.returned
  have failed := socketFailed grants returned
  let t1 := op4883f8ff u
  have pc0 : u.rip = plus p.entry 129 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ = ⟨plus p.entry 129,4,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 133 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 129 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 129 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4883f8ff_eq u h.live]
    exact .nil _
  have cond : Cc.e.eval t1.flags = bad := by
    rw [← test]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    change Cc.e.eval (Flags.sub .q u.regs.rax (-1) u.flags) = true ↔ _
    rw [winTest,decide_eq_true_eq]
    exact failed
  let jump := {t1 with rip := plus p.entry (if bad then 481 else 139)}
  have moved : op0f8456010000 t1 = jump := by
    unfold op0f8456010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 481) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 481) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 133+6+(342) = plus p.entry 481 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t1 [cpu .bind .windowsX86 p 133 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .e 342, 6⟩ = ⟨plus p.entry 133,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 133 6 (by decide) (by decide) (by decide)
      ⟨.jcc .e 342, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8456010000_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,rfl⟩,returned⟩

theorem saveHandle_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 139 r none)
    (got : socketReturned .windows (u.regs.rax) (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u (savedPlan p .windowsX86) t ∧
      Positioned .windows p s t 142 r (some fd) := by
  let t1 := op4989c5 u
  have pc0 : u.rip = plus p.entry 139 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩ = ⟨plus p.entry 139,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 142 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 139 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 139 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r13) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4989c5_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,?_,h.draft⟩,loc⟩⟩
  intro v hv
  cases hv
  exact got

end Quic.ShellUDP.Bind.X86_64.BindProof
