import Proofs.QuicShellBindX86HelperCall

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

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem check_mode_status {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 150 r d)
    (status : u.regs.rax = 0) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 150 3 .none,cpu .bind .macosX86 p 153 6 .none] t ∧
      Positioned .macos p s t 159 r d ∧ t.mem = u.mem := by
  let t1 := op4885c0 u
  have pc0 : u.rip = plus p.entry 150 := h.here
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 150,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 153 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 150 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 150 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    exact .nil _
  generalize test : false = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    rw [← test]
    change Cc.ne.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = false
    rw [status];rfl
  let jump := {t1 with rip := plus p.entry (if bad then 473 else 159)}
  have moved : op0f853a010000 t1 = jump := by
    unfold op0f853a010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 473) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 473) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 153+6+(314) = plus p.entry 473 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 153 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 314, 6⟩ = ⟨plus p.entry 153,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 153 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 314, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f853a010000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry 159 := by
    simp [jump,← test]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem check_mode_output {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 159 r d)
    (code : BitVec 32) (out : u.mem.readSize .q (addr .macosX86 p+24) = code.zeroExtend 64) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 159 6 (.frame .read 24 8),cpu .bind .macosX86 p 165 6 .none] t ∧
      Positioned .macos p s t (if code ≠ 0 then 473 else 171) r d ∧ t.mem = u.mem := by
  let t1 := op48837c241800 u
  have pc0 : u.rip = plus p.entry 159 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 6⟩ = ⟨plus p.entry 159,6,Operand.data .bind .macosX86 p (.frame .read 24 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 165 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 159 6 (.frame .read 24 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 159 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48837c241800_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    rw [← test]
    have ptr : u.regs.rsp+24 = addr .macosX86 p+24 := by
      rw [h.sp];simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
    change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rsp+24)) 0 u.flags) = _
    rw [ptr,out]
    simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc_q,BitVec.zeroExtend,extend32]
    apply Bool.eq_iff_iff.mpr;simp
  let jump := {t1 with rip := plus p.entry (if bad then 473 else 171)}
  have moved : op0f852e010000 t1 = jump := by
    unfold op0f852e010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 473) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 473) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 165+6+(302) = plus p.entry 473 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 165 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 302, 6⟩ = ⟨plus p.entry 165,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 165 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 302, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f852e010000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 473 else 171) := by
    simp [jump,← test]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem check_flag_status {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 203 r d)
    (status : u.regs.rax = 0) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 203 3 .none,cpu .bind .macosX86 p 206 6 .none] t ∧
      Positioned .macos p s t 212 r d ∧ t.mem = u.mem := by
  let t1 := op4885c0 u
  have pc0 : u.rip = plus p.entry 203 := h.here
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 203,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 206 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 203 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 203 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    exact .nil _
  generalize test : false = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    rw [← test]
    change Cc.ne.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = false
    rw [status];rfl
  let jump := {t1 with rip := plus p.entry (if bad then 473 else 212)}
  have moved : op0f8505010000 t1 = jump := by
    unfold op0f8505010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 473) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 473) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 206+6+(261) = plus p.entry 473 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 206 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 261, 6⟩ = ⟨plus p.entry 206,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 206 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 261, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8505010000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry 212 := by
    simp [jump,← test]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem check_flag_output {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 212 r d)
    (code : BitVec 32) (out : u.mem.readSize .q (addr .macosX86 p+24) = code.zeroExtend 64) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 212 6 (.frame .read 24 8),cpu .bind .macosX86 p 218 6 .none] t ∧
      Positioned .macos p s t (if code ≠ 0 then 473 else 224) r d ∧ t.mem = u.mem := by
  let t1 := op48837c241800 u
  have pc0 : u.rip = plus p.entry 212 := h.here
  have ev0 : observe u ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 6⟩ = ⟨plus p.entry 212,6,Operand.data .bind .macosX86 p (.frame .read 24 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 218 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 212 6 (.frame .read 24 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 212 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48837c241800_eq u h.live]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : Cc.ne.eval t1.flags = bad := by
    rw [← test]
    have ptr : u.regs.rsp+24 = addr .macosX86 p+24 := by
      rw [h.sp];simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
    change Cc.ne.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rsp+24)) 0 u.flags) = _
    rw [ptr,out]
    simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc_q,BitVec.zeroExtend,extend32]
    apply Bool.eq_iff_iff.mpr;simp
  let jump := {t1 with rip := plus p.entry (if bad then 473 else 224)}
  have moved : op0f85f9000000 t1 = jump := by
    unfold op0f85f9000000
    rw [cond,loc]
    have valid : canonical (plus p.entry 473) = true := by
      apply e.canonicalCode
      have hit := offset_in e.geometry.code (inside_offset e.geometry.code (d := 473) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 218+6+(249) = plus p.entry 473 by simp [plus,BitVec.add_assoc]]
    cases bad
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosX86 p 218 6 .none] jump := by
    have ev : observe t1 ⟨.jcc .ne 249, 6⟩ = ⟨plus p.entry 218,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 218 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 249, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f85f9000000_eq t1 h.live,moved]
    exact .nil _
  have atEnd : jump.rip = plus p.entry (if code ≠ 0 then 473 else 224) := by
    simp [jump,← test]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
