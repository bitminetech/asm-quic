import Proofs.QuicShellBindARM64HelperCall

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

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem check_mode_status {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 152 r d)
    (status : reg u 0 = 0) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 152 4 .none] t ∧
      Positioned .macos p s t 156 r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : false = bad
  have cond : ((reg u 0 == 0#64) != true) = bad := by
    rw [← test]
    rw [status];rfl
  let jump := {u with pc := plus p.entry (if bad then 444 else 156)}
  have moved : opb5000920 u = jump := by
    unfold opb5000920
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 152 4 .none] jump := by
    have ev : observe u (.cbz .W64 true (.gpr 0) 292) = ⟨plus p.entry 152,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨38,by decide⟩
      (.cbz .W64 true (.gpr 0) 292) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [opb5000920_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry 156 := by
    simp [jump,← test]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem check_mode_output {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 156 r d)
    (code : BitVec 32) (out : u.mem.read64 (addr .macosArm p+24) = code.zeroExtend 64) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 156 4 (.frame .read 120 8),cpu .bind .macosArm p 160 4 .none] t ∧
      Positioned .macos p s t (if code ≠ 0 then 444 else 164) r d ∧ t.mem = u.mem := by
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame e.geometry)
  have read : u.mem.canRead (u.sp+120) 8 = true := by
    rw [h.sp];exact h.broad.readable _ _ (e.stackRead _ _ (e.geometry.room 120 8 (by decide) (by decide)))
  let t1 := opf9403fe9 u
  have pc0 : u.pc = plus p.entry 156 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 120)) = ⟨plus p.entry 156,4,Operand.data .bind .macosArm p (.frame .read 120 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.sp = p.frame .bind .macosArm from h.sp,plus]
  have loc : t1.pc = plus p.entry 160 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 156 4 (.frame .read 120 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨39,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 120)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9403fe9_eq _ u align read]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : ((reg t1 9 == 0#64) != true) = bad := by
    rw [← test]
    have ptr : u.sp+120 = addr .macosArm p+24 := by
      rw [h.sp];simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
    change ((u.mem.read64 (u.sp+120) == 0#64) != true) = _
    rw [ptr,out,extend32]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with pc := plus p.entry (if bad then 444 else 164)}
  have moved : opb50008e9 t1 = jump := by
    unfold opb50008e9
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosArm p 160 4 .none] jump := by
    have ev : observe t1 (.cbz .W64 true (.gpr 9) 284) = ⟨plus p.entry 160,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨40,by decide⟩
      (.cbz .W64 true (.gpr 9) 284) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [opb50008e9_eq _ t1,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 444 else 164) := by
    simp [jump,← test]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem check_flag_status {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 192 r d)
    (status : reg u 0 = 0) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 192 4 .none] t ∧
      Positioned .macos p s t 196 r d ∧ t.mem = u.mem := by
  have loc := h.here
  generalize test : false = bad
  have cond : ((reg u 0 == 0#64) != true) = bad := by
    rw [← test]
    rw [status];rfl
  let jump := {u with pc := plus p.entry (if bad then 444 else 196)}
  have moved : opb50007e0 u = jump := by
    unfold opb50007e0
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 192 4 .none] jump := by
    have ev : observe u (.cbz .W64 true (.gpr 0) 252) = ⟨plus p.entry 192,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := u) e h.broad ⟨48,by decide⟩
      (.cbz .W64 true (.gpr 0) 252) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [opb50007e0_eq _ u,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry 196 := by
    simp [jump,← test]
  exact ⟨jump,edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

theorem check_flag_output {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 196 r d)
    (code : BitVec 32) (out : u.mem.read64 (addr .macosArm p+24) = code.zeroExtend 64) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 196 4 (.frame .read 120 8),cpu .bind .macosArm p 200 4 .none] t ∧
      Positioned .macos p s t (if code ≠ 0 then 444 else 204) r d ∧ t.mem = u.mem := by
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame e.geometry)
  have read : u.mem.canRead (u.sp+120) 8 = true := by
    rw [h.sp];exact h.broad.readable _ _ (e.stackRead _ _ (e.geometry.room 120 8 (by decide) (by decide)))
  let t1 := opf9403fe9 u
  have pc0 : u.pc = plus p.entry 196 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 120)) = ⟨plus p.entry 196,4,Operand.data .bind .macosArm p (.frame .read 120 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.sp = p.frame .bind .macosArm from h.sp,plus]
  have loc : t1.pc = plus p.entry 200 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 196 4 (.frame .read 120 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨49,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 120)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9403fe9_eq _ u align read]
    exact .nil _
  generalize test : decide (code ≠ 0) = bad
  have cond : ((reg t1 9 == 0#64) != true) = bad := by
    rw [← test]
    have ptr : u.sp+120 = addr .macosArm p+24 := by
      rw [h.sp];simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
    change ((u.mem.read64 (u.sp+120) == 0#64) != true) = _
    rw [ptr,out,extend32]
    apply Bool.eq_iff_iff.mpr
    simp
  let jump := {t1 with pc := plus p.entry (if bad then 444 else 204)}
  have moved : opb50007a9 t1 = jump := by
    unfold opb50007a9
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t1 [cpu .bind .macosArm p 200 4 .none] jump := by
    have ev : observe t1 (.cbz .W64 true (.gpr 9) 244) = ⟨plus p.entry 200,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨50,by decide⟩
      (.cbz .W64 true (.gpr 9) 244) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [opb50007a9_eq _ t1,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if code ≠ 0 then 444 else 204) := by
    simp [jump,← test]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩,rfl⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
