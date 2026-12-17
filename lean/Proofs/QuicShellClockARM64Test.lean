import Proofs.QuicShellClockARM64Query

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false



theorem failedTime (x : BitVec 64) (bad : 2^64-4095 ≤ x.toNat) :
    ConditionHolds .NE (AddWithCarry64 x (~~~0#64) true).2 = true := by
  let a := 18446744073709551616#65
  have sum : (a + x.setWidth 65).setWidth 64 = x := by
    apply BitVec.eq_of_toNat_eq
    simp [a,BitVec.toNat_add,BitVec.toNat_setWidth]
    omega
  simp only [ConditionHolds,AddWithCarry64,ite_true,← BitVec.add_assoc]
  change (!((a + x.setWidth 65).setWidth 64 == 0#64)) = true
  rw [sum];simp;intro h;rw [h] at bad;contradiction

theorem monoOK {l : Load .linuxArm} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.pc = plus p.entry 48) (value : reg u 0 = 0) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.monoTestPlan p .linuxArm) t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 56 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 48 := atPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100001f u
  have next0 : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 52 := next0
  have ev1 : observe t1 (.bCond .NE 132) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .NE t1.pstate) = false := by
    change ConditionHolds .NE (AddWithCarry64 (reg u 0) (~~~0#64) true).2 = false
    rw [value];rfl
  let t2 : State := {t1 with pc := plus p.entry 56}
  have take1 : op54000421 t1 = t2 := by
    unfold op54000421
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 56 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 48 4 .none,cpu .clock .linuxArm p 52 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100001f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .NE 132) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op54000421_eq _ t1,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next1,rfl⟩

theorem monoFailed {l : Load .linuxArm} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.pc = plus p.entry 48) (x : Word) (value : reg u 0 = x) (bad : 2^64-4095 ≤ x.toNat) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.monoTestPlan p .linuxArm) t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 184 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 48 := atPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) = ⟨plus p.entry 48,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100001f u
  have next0 : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 52 := next0
  have ev1 : observe t1 (.bCond .NE 132) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .NE t1.pstate) = true := by
    change ConditionHolds .NE (AddWithCarry64 (reg u 0) (~~~0#64) true).2 = true
    rw [value];exact failedTime x bad
  let t2 : State := {t1 with pc := plus p.entry 184}
  have take1 : op54000421 t1 = t2 := by
    unfold op54000421
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 184 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 48 4 .none,cpu .clock .linuxArm p 52 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100001f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.bCond .NE 132) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op54000421_eq _ t1,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next1,rfl⟩

theorem wallOK {l : Load .linuxArm} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.pc = plus p.entry 104) (value : reg u 0 = 0) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.wallTestPlan p .linuxArm) t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 112 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 104 := atPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) = ⟨plus p.entry 104,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100001f u
  have next0 : t1.pc = plus p.entry 108 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 108 := next0
  have ev1 : observe t1 (.bCond .NE 76) = ⟨plus p.entry 108,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .NE t1.pstate) = false := by
    change ConditionHolds .NE (AddWithCarry64 (reg u 0) (~~~0#64) true).2 = false
    rw [value];rfl
  let t2 : State := {t1 with pc := plus p.entry 112}
  have take1 : op54000261 t1 = t2 := by
    unfold op54000261
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 112 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 104 4 .none,cpu .clock .linuxArm p 108 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨26,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100001f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨27,by decide⟩
      (.bCond .NE 76) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op54000261_eq _ t1,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next1,rfl⟩

theorem wallFailed {l : Load .linuxArm} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.pc = plus p.entry 104) (x : Word) (value : reg u 0 = x) (bad : 2^64-4095 ≤ x.toNat) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.wallTestPlan p .linuxArm) t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 184 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 104 := atPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) = ⟨plus p.entry 104,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100001f u
  have next0 : t1.pc = plus p.entry 108 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 108 := next0
  have ev1 : observe t1 (.bCond .NE 76) = ⟨plus p.entry 108,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .NE t1.pstate) = true := by
    change ConditionHolds .NE (AddWithCarry64 (reg u 0) (~~~0#64) true).2 = true
    rw [value];exact failedTime x bad
  let t2 : State := {t1 with pc := plus p.entry 184}
  have take1 : op54000261 t1 = t2 := by
    unfold op54000261
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 184 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 104 4 .none,cpu .clock .linuxArm p 108 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨26,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100001f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨27,by decide⟩
      (.bCond .NE 76) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op54000261_eq _ t1,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next1,rfl⟩

end Quic.ShellTime.ARM64
