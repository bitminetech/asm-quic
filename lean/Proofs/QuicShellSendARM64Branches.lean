import Proofs.QuicShellSendARM64Cursor
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.ARM64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

theorem subCs (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega


theorem testNE (x : Word) :
    ConditionHolds .NE (AddWithCarry64 x (~~~1#64) true).2 = decide (x ≠ 1) := by
  let a := 18446744073709551615#65
  have sum : (a + x.setWidth 65).setWidth 64 = x-1 := by
    apply BitVec.eq_of_toNat_eq
    simp [a,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_sub]
  simp only [ConditionHolds,AddWithCarry64,ite_true,← BitVec.add_assoc]
  change (!((a + x.setWidth 65).setWidth 64 == 0#64)) = _
  rw [sum]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem endTest_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    {off : Nat} (h : Cursor .linux p s w off u)
    (ord : off = Send.stop w) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.testPlan p .linuxArm) t ∧
      LoopState .linux p s w off 160 t := by
  have g := e.geometry
  let t1 := opeb15029f u
  have pc0 : u.pc = plus p.entry 48 := h.pc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) = ⟨plus p.entry 48,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 48 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb15029f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~(reg u 21)) true).2 = true
    rw [subCs,h.here,h.limit]
    simp [ord]
  let jump : State := {t1 with pc := plus p.entry 160}
  have moved : op54000362 t1 = jump := by
    unfold op54000362
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p) p.ret t1 [cpu .send .linuxArm p 52 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 108) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .CS 108) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000362_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem more_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    {off : Nat} (h : Cursor .linux p s w off u)
    (ord : plus p.list off < plus p.list (Send.stop w)) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.testPlan p .linuxArm) t ∧
      LoopState .linux p s w off 56 t := by
  have g := e.geometry
  let t1 := opeb15029f u
  have pc0 : u.pc = plus p.entry 48 := h.pc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) = ⟨plus p.entry 48,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 48 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb15029f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~(reg u 21)) true).2 = false
    rw [subCs,h.here,h.limit]
    apply decide_eq_false
    exact Nat.not_le_of_lt ord
  let jump : State := {t1 with pc := plus p.entry 56}
  have moved : op54000362 t1 = jump := by
    unfold op54000362
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p) p.ret t1 [cpu .send .linuxArm p 52 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 108) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .CS 108) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000362_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem exit_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    (atEnd : Cursor .linux p s w (Send.stop w) t) :
    Executes (engine .linux p) p.ret t [] (Send.testPlan p .linuxArm ++ Send.finishPlan p .linuxArm)
      ((model .linux).Post p s w) := by
  obtain ⟨u,edge,h⟩ := endTest_linux e atEnd rfl
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 160 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 160,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 160 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨40,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable loc
  apply ((edge.append run).append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read8 x = _
  rw [mem]
  exact h.broad.outside x (fun hit => away (.inl (.inl hit)))

theorem back_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    (next : Nat) (h : LoopState .linux p s w next 156 u) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.backPlan p .linuxArm) t ∧ Cursor .linux p s w next t := by
  have g := e.geometry
  let v : State := {u with pc := plus p.entry 48}
  have ev : observe u (.b (-108)) = ⟨plus p.entry 156,4,[]⟩ := by simp only [observe,h.pc]
  have loc : v.pc = plus p.entry 48 := rfl
  have pos : (op17ffffe5 u).pc = plus p.entry 48 := by
    change u.pc+(-108) = _
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have eqv : op17ffffe5 u = v := by
    unfold op17ffffe5 v
    rw [h.pc]
    simp [plus,BitVec.add_assoc]
  have stav : Stable .linux p s v := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  have cur : Cursor .linux p s w next v := ⟨stav,loc,h.ctx,h.here,h.limit,h.aligned⟩
  refine ⟨v,?_,cur⟩
  refine congrStep (bodyStep (t := u) e h.broad ⟨39,by decide⟩
    (.b (-108)) (by rfl) h.pc h.live (by intro eq; cases eq) ?_) ev
  rw [op17ffffe5_eq _ u,eqv]
  exact .nil _

theorem endTest_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    {off : Nat} (h : Cursor .macos p s w off u)
    (ord : off = Send.stop w) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.testPlan p .macosArm) t ∧
      LoopState .macos p s w off 156 t := by
  have g := e.geometry
  let t1 := opeb15029f u
  have pc0 : u.pc = plus p.entry 48 := h.pc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) = ⟨plus p.entry 48,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 48 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb15029f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~(reg u 21)) true).2 = true
    rw [subCs,h.here,h.limit]
    simp [ord]
  let jump : State := {t1 with pc := plus p.entry 156}
  have moved : op54000342 t1 = jump := by
    unfold op54000342
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p) p.ret t1 [cpu .send .macosArm p 52 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 104) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .CS 104) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000342_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem more_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    {off : Nat} (h : Cursor .macos p s w off u)
    (ord : plus p.list off < plus p.list (Send.stop w)) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.testPlan p .macosArm) t ∧
      LoopState .macos p s w off 56 t := by
  have g := e.geometry
  let t1 := opeb15029f u
  have pc0 : u.pc = plus p.entry 48 := h.pc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) = ⟨plus p.entry 48,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 48 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb15029f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~(reg u 21)) true).2 = false
    rw [subCs,h.here,h.limit]
    apply decide_eq_false
    exact Nat.not_le_of_lt ord
  let jump : State := {t1 with pc := plus p.entry 56}
  have moved : op54000342 t1 = jump := by
    unfold op54000342
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p) p.ret t1 [cpu .send .macosArm p 52 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 104) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .CS 104) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000342_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem exit_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    (atEnd : Cursor .macos p s w (Send.stop w) t) :
    Executes (engine .macos p) p.ret t [] (Send.testPlan p .macosArm ++ Send.finishPlan p .macosArm)
      ((model .macos).Post p s w) := by
  obtain ⟨u,edge,h⟩ := endTest_macos e atEnd rfl
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 156 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 156,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 160 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 156 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨39,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable loc
  apply ((edge.append run).append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read8 x = _
  rw [mem]
  exact h.broad.outside x (fun hit => away (.inl (.inl hit)))

theorem back_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    (next : Nat) (h : LoopState .macos p s w next 152 u) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.backPlan p .macosArm) t ∧ Cursor .macos p s w next t := by
  have g := e.geometry
  let v : State := {u with pc := plus p.entry 48}
  have ev : observe u (.b (-104)) = ⟨plus p.entry 152,4,[]⟩ := by simp only [observe,h.pc]
  have loc : v.pc = plus p.entry 48 := rfl
  have pos : (op17ffffe6 u).pc = plus p.entry 48 := by
    change u.pc+(-104) = _
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have eqv : op17ffffe6 u = v := by
    unfold op17ffffe6 v
    rw [h.pc]
    simp [plus,BitVec.add_assoc]
  have stav : Stable .macos p s v := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  have cur : Cursor .macos p s w next v := ⟨stav,loc,h.ctx,h.here,h.limit,h.aligned⟩
  refine ⟨v,?_,cur⟩
  refine congrStep (bodyStep (t := u) e h.broad ⟨38,by decide⟩
    (.b (-104)) (by rfl) h.pc h.live (by intro eq; cases eq) ?_) ev
  rw [op17ffffe6_eq _ u,eqv]
  exact .nil _

theorem endTest_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    {off : Nat} (h : Cursor .windows p s w off u)
    (ord : off = Send.stop w) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.testPlan p .windowsArm) t ∧
      LoopState .windows p s w off 156 t := by
  have g := e.geometry
  let t1 := opeb15029f u
  have pc0 : u.pc = plus p.entry 48 := h.pc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) = ⟨plus p.entry 48,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 48 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb15029f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~(reg u 21)) true).2 = true
    rw [subCs,h.here,h.limit]
    simp [ord]
  let jump : State := {t1 with pc := plus p.entry 156}
  have moved : op54000342 t1 = jump := by
    unfold op54000342
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p) p.ret t1 [cpu .send .windowsArm p 52 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 104) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .CS 104) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000342_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem more_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    {off : Nat} (h : Cursor .windows p s w off u)
    (ord : plus p.list off < plus p.list (Send.stop w)) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.testPlan p .windowsArm) t ∧
      LoopState .windows p s w off 56 t := by
  have g := e.geometry
  let t1 := opeb15029f u
  have pc0 : u.pc = plus p.entry 48 := h.pc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) = ⟨plus p.entry 48,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 48 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb15029f_eq _ u]
    exact .nil _
  have test : ConditionHolds .CS t1.pstate = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 20) (~~~(reg u 21)) true).2 = false
    rw [subCs,h.here,h.limit]
    apply decide_eq_false
    exact Nat.not_le_of_lt ord
  let jump : State := {t1 with pc := plus p.entry 56}
  have moved : op54000342 t1 = jump := by
    unfold op54000342
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p) p.ret t1 [cpu .send .windowsArm p 52 4 .none] jump := by
    have ev : observe t1 (.bCond .CS 104) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .CS 104) (by rfl) loc h.live (by intro eq;cases eq) ?_) ev
    rw [op54000342_eq _ t1,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem exit_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    (atEnd : Cursor .windows p s w (Send.stop w) t) :
    Executes (engine .windows p) p.ret t [] (Send.testPlan p .windowsArm ++ Send.finishPlan p .windowsArm)
      ((model .windows).Post p s w) := by
  obtain ⟨u,edge,h⟩ := endTest_windows e atEnd rfl
  let t1 := opd2800000 u
  have pc0 : u.pc = plus p.entry 156 := h.pc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 156,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 160 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 156 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨39,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable loc
  apply ((edge.append run).append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read8 x = _
  rw [mem]
  exact h.broad.outside x (fun hit => away (.inl (.inl hit)))

theorem back_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    (next : Nat) (h : LoopState .windows p s w next 152 u) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.backPlan p .windowsArm) t ∧ Cursor .windows p s w next t := by
  have g := e.geometry
  let v : State := {u with pc := plus p.entry 48}
  have ev : observe u (.b (-104)) = ⟨plus p.entry 152,4,[]⟩ := by simp only [observe,h.pc]
  have loc : v.pc = plus p.entry 48 := rfl
  have pos : (op17ffffe6 u).pc = plus p.entry 48 := by
    change u.pc+(-104) = _
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have eqv : op17ffffe6 u = v := by
    unfold op17ffffe6 v
    rw [h.pc]
    simp [plus,BitVec.add_assoc]
  have stav : Stable .windows p s v := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  have cur : Cursor .windows p s w next v := ⟨stav,loc,h.ctx,h.here,h.limit,h.aligned⟩
  refine ⟨v,?_,cur⟩
  refine congrStep (bodyStep (t := u) e h.broad ⟨38,by decide⟩
    (.b (-104)) (by rfl) h.pc h.live (by intro eq; cases eq) ?_) ev
  rw [op17ffffe6_eq _ u,eqv]
  exact .nil _

end Quic.ShellUDP.ARM64.SendProof
