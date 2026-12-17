import Proofs.QuicShellWaitARM64Macos



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (millis)

def WinReady (p : Key) (s : State) (w : Resources) (us : Nat) (u : State) :=
  if w.sockets.isEmpty then
    Armed .windows p s w u ∧ u.pc = plus p.entry 168 ∧
      reg u 23 = BitVec.ofNat 64 (millis us)
  else Loop .windows p s w us w.sockets.length 144 u

theorem stopWin {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) (us : Nat) (u : State)
    (h : Loop .windows p s w us w.sockets.length 92 u) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsArm ++ Wait.emptyPlan p .windowsArm) t ∧
      WinReady p s w us t := by
  obtain ⟨v,check,hv⟩ := stop_windows e input h rfl
  by_cases nil : w.sockets = []
  · obtain ⟨z,skip,hz⟩ := empty_windows e input hv nil
    refine ⟨z,check.append skip,?_⟩
    rw [WinReady,if_pos (by rw [nil];rfl)]
    exact ⟨hz.toArmed,hz.loc,hz.timed⟩
  · obtain ⟨z,pass,hz⟩ := some_windows e input hv nil
    refine ⟨z,check.append pass,?_⟩
    rw [WinReady,if_neg (by simpa using nil)]
    exact hz

theorem nap {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (us : Nat) (ok : us ≤ 60000000) (h : Armed .windows p s w u)
    (pos : u.pc = plus p.entry 168)
    (time : reg u 23 = BitVec.ofNat 64 (millis us)) :
    let q := Query.sleep (millis us)
    Executes (engine .windows p) p.ret u [⟨q,.unit⟩]
      (Wait.napPath .windowsArm p q ++ Wait.finishPath .windowsArm p) (Wait.Exit (model .windows) p s) := by
  intro q
  let t1 := op2a1703e0 u
  have pc0 : u.pc = plus p.entry 168 := pos
  have ev0 : observe u (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0) = ⟨plus p.entry 168,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.pc = plus p.entry 172 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 168 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨42,by decide⟩
      (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 23) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op2a1703e0_eq _ u]
    exact .nil _
  have active : Armed .windows p s w t1 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩
  have ms : (args t1).a0 = BitVec.ofNat 64 (millis us) := by
    change ((reg u 23).setWidth 32).setWidth 64 = _
    rw [time];exact lowCount _ (by unfold millis;omega)
  have allowed : Permitted .windows p t1 .second := by
    exact allowedPair (allowedEmpty (os := .windows) (p := p) (t := t1)) allowedEmpty
  obtain ⟨t,call,xfer⟩ := transfer_windows_2 e active loc q rfl
    (⟨rfl,rfl,ms⟩) allowed
  have within : ∀ v, Wait.touched .windowsArm .second (args t) v → transient .windows p v := by
    intro v hit
    rcases hit with a | a <;> exact False.elim (Nat.not_lt_zero _ a.2)
  refine (run.append call).thenRun (ys := .native none .second q :: Wait.finishPath .windowsArm p) ?_
  refine .invoke xfer.early xfer.gate xfer.call.ready (sleepPossible _) ?_
  intro v r
  change Reply .windows p t .second .unit v at r
  obtain ⟨after,atPC⟩ := xfer.call.after e.geometry r within
  exact exit_windows e after.toStable atPC

theorem pollFlags (x : Word) :
    ConditionHolds .NE (AddWithCarry32 (x.setWidth 32) 1 false).2 =
      (!(x.setWidth 32 == -1)) := by
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry32, Bool.false_eq_true, if_false, beq_iff_eq]
  change (((0#33 + ((1#32).setWidth 33 + (x.setWidth 32).setWidth 33)).setWidth 32) = 0#32) ↔ _
  bv_omega

theorem poll_ok {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.pc = plus p.entry 160)
    (test : (reg u 0).setWidth 32 ≠ -1) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.checkPlan p .windowsArm) t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 176 ∧
      reg t 23 = reg u 23 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 160 := atPC
  have ev0 : observe u (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) = ⟨plus p.entry 160,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op3100041f u
  have next0 : t1.pc = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 164 := next0
  have ev : observe t1 (.bCond .NE 12) = ⟨plus p.entry 164,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .NE t1.pstate) = true := by
    change ConditionHolds .NE (AddWithCarry32 ((reg u 0).setWidth 32) 1 false).2 = _
    rw [pollFlags];simp only [Bool.not_eq_true',Bool.not_eq_false',beq_eq_false_iff_ne,beq_iff_eq];exact test
  let z : State := {t1 with pc := plus p.entry 176}
  have turn : op54000061 t1 = z := by
    unfold op54000061
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 160 4 .none,cpu .wait .windowsArm p 164 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨40,by decide⟩
      (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op3100041f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨41,by decide⟩
      (.bCond .NE 12) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000061_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,rfl⟩

theorem poll_error {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.pc = plus p.entry 160)
    (test : (reg u 0).setWidth 32 = -1) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.checkPlan p .windowsArm) t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 168 ∧
      reg t 23 = reg u 23 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 160 := atPC
  have ev0 : observe u (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) = ⟨plus p.entry 160,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op3100041f u
  have next0 : t1.pc = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 164 := next0
  have ev : observe t1 (.bCond .NE 12) = ⟨plus p.entry 164,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .NE t1.pstate) = false := by
    change ConditionHolds .NE (AddWithCarry32 ((reg u 0).setWidth 32) 1 false).2 = _
    rw [pollFlags];simp only [Bool.not_eq_true',Bool.not_eq_false',beq_eq_false_iff_ne,beq_iff_eq];exact test
  let z : State := {t1 with pc := plus p.entry 168}
  have turn : op54000061 t1 = z := by
    unfold op54000061
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 160 4 .none,cpu .wait .windowsArm p 164 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨40,by decide⟩
      (.addSubImm .W32 .ADDS .xzr (.gpr 0) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op3100041f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨41,by decide⟩
      (.bCond .NE 12) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000061_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,rfl⟩

end Quic.ShellTime.ARM64.WaitProof
