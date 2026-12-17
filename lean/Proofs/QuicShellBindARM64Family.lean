import Proofs.QuicShellBindARM64Terminal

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

theorem family_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 132 r (some fd))
    (input : Inputs .linux ((model .linux).reader s) p w) :
    ∃ t, Segment (engine .linux p env) p.ret u (familyPlan p .linuxArm) t ∧
      Positioned .linux p s t (if w.address.family = .ipv4 then 184 else 144) r (some fd) := by
  have value := familyAt (os := .linux) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  have grant : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [ptr,show p.input + 0 = p.input by simp]
    exact h.broad.readable _ _ (e.inputRead _ _ (familyRoom e.geometry))
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 132 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 132,4,Operand.data .bind .linuxArm p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 20#5 = p.input from ptr,plus]
  let t2 := opf100193f t1
  have pc1 : t1.pc = plus p.entry 136 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) = ⟨plus p.entry 136,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 140 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 132 4 (.request 0 8),cpu .bind .linuxArm p 136 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨33,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨34,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf100193f_eq _ t1]
    exact .nil _
  generalize test : decide (w.address.family = .ipv4) = bad
  have cond : ConditionHolds .NE t2.pstate = bad := by
    rw [← test]
    change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+0)) (~~~6#64) true).2 = _
    rw [ptr,value]
    cases w.address.family <;> decide
  let jump := {t2 with pc := plus p.entry (if bad then 184 else 144)}
  have moved : op54000161 t2 = jump := by
    unfold op54000161
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t2 [cpu .bind .linuxArm p 140 4 .none] jump := by
    have ev : observe t2 (.bCond .NE 44) = ⟨plus p.entry 140,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨35,by decide⟩
      (.bCond .NE 44) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000161_eq _ t2,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if w.address.family = .ipv4 then 184 else 144) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩⟩

theorem family_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 204 r (some fd))
    (input : Inputs .macos ((model .macos).reader s) p w) :
    ∃ t, Segment (engine .macos p env) p.ret u (familyPlan p .macosArm) t ∧
      Positioned .macos p s t (if w.address.family = .ipv4 then 252 else 216) r (some fd) := by
  have value := familyAt (os := .macos) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  have grant : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [ptr,show p.input + 0 = p.input by simp]
    exact h.broad.readable _ _ (e.inputRead _ _ (familyRoom e.geometry))
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 204 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 204,4,Operand.data .bind .macosArm p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 20#5 = p.input from ptr,plus]
  let t2 := opf100193f t1
  have pc1 : t1.pc = plus p.entry 208 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) = ⟨plus p.entry 208,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 212 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 204 4 (.request 0 8),cpu .bind .macosArm p 208 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨51,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨52,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf100193f_eq _ t1]
    exact .nil _
  generalize test : decide (w.address.family = .ipv4) = bad
  have cond : ConditionHolds .NE t2.pstate = bad := by
    rw [← test]
    change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+0)) (~~~6#64) true).2 = _
    rw [ptr,value]
    cases w.address.family <;> decide
  let jump := {t2 with pc := plus p.entry (if bad then 252 else 216)}
  have moved : op54000141 t2 = jump := by
    unfold op54000141
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t2 [cpu .bind .macosArm p 212 4 .none] jump := by
    have ev : observe t2 (.bCond .NE 40) = ⟨plus p.entry 212,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨53,by decide⟩
      (.bCond .NE 40) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000141_eq _ t2,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if w.address.family = .ipv4 then 252 else 216) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩⟩

theorem family_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 184 r (some fd))
    (input : Inputs .windows ((model .windows).reader s) p w) :
    ∃ t, Segment (engine .windows p env) p.ret u (familyPlan p .windowsArm) t ∧
      Positioned .windows p s t (if w.address.family = .ipv4 then 232 else 196) r (some fd) := by
  have value := familyAt (os := .windows) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  have grant : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [ptr,show p.input + 0 = p.input by simp]
    exact h.broad.readable _ _ (e.inputRead _ _ (familyRoom e.geometry))
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 184 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 184,4,Operand.data .bind .windowsArm p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 20#5 = p.input from ptr,plus]
  let t2 := opf100193f t1
  have pc1 : t1.pc = plus p.entry 188 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) = ⟨plus p.entry 188,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 192 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 184 4 (.request 0 8),cpu .bind .windowsArm p 188 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨46,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨47,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf100193f_eq _ t1]
    exact .nil _
  generalize test : decide (w.address.family = .ipv4) = bad
  have cond : ConditionHolds .NE t2.pstate = bad := by
    rw [← test]
    change ConditionHolds .NE (AddWithCarry64 (u.mem.read64 (reg u 20+0)) (~~~6#64) true).2 = _
    rw [ptr,value]
    cases w.address.family <;> decide
  let jump := {t2 with pc := plus p.entry (if bad then 232 else 196)}
  have moved : op54000141 t2 = jump := by
    unfold op54000141
    rw [cond,loc]
    cases bad <;> simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t2 [cpu .bind .windowsArm p 192 4 .none] jump := by
    have ev : observe t2 (.bCond .NE 40) = ⟨plus p.entry 192,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨48,by decide⟩
      (.bCond .NE 40) (by rfl) loc h.live (by intro x; cases x) ?_) ev
    rw [op54000141_eq _ t2,moved]
    exact .nil _
  have atEnd : jump.pc = plus p.entry (if w.address.family = .ipv4 then 232 else 196) := by
    simp only [jump,← test,decide_eq_true_eq]
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,atEnd⟩⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
