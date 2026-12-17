import Proofs.QuicShellClockARM64Ask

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


theorem failedCheck {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s u) (initPC : u.pc = plus p.entry 160)
    (x : Word) (value : reg u 0 = x) (bad : x = 0 ∨ 2^64 - 4095 ≤ x.toNat) :
    ∃ z, Segment (engine .linux p) p.ret u (Clock.checkPlan p .linuxArm) z ∧ Failed .linux p s z := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 160 := initPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) = ⟨plus p.entry 160,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100001f u
  have next0 : t1.pc = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 164 := next0
  have ev1 : observe t1 (.bCond .LE 20) = ⟨plus p.entry 164,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .LE t1.pstate) = true := by
    change ConditionHolds .LE (AddWithCarry64 (reg u 0) (~~~0#64) true).2 = true
    rw [signedTest,value];exact noProgress _ bad
  let t2 : State := {t1 with pc := plus p.entry 184}
  have take1 : op540000ad t1 = t2 := by
    unfold op540000ad
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 184 := rfl
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxArm p 160 4 .none,cpu .clock .linuxArm p 164 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨40,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100001f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨41,by decide⟩
      (.bCond .LE 20) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op540000ad_eq _ t1,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next1⟩⟩

theorem nextCheck {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s u) (initPC : u.pc = plus p.entry 160)
    (i k : Nat) (idx : reg u 20 = BitVec.ofNat 64 i) (value : reg u 0 = BitVec.ofNat 64 k)
    (positive : 0 < k) (small : k ≤ 32) :
    ∃ z, Segment (engine .linux p) p.ret u (Clock.checkPlan p .linuxArm ++ Clock.nextReadPlan p .linuxArm) z ∧
      Active .linux p s z ∧ z.pc = plus p.entry 124 ∧
      reg z 20 = BitVec.ofNat 64 (i+k) ∧ z.mem = u.mem := by
  have g := e.geometry
  have good : 0 < (BitVec.ofNat 64 k).toNat ∧ (BitVec.ofNat 64 k).toNat ≤ 32 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact ⟨positive,small⟩
  have pc0 : u.pc = plus p.entry 160 := initPC
  have ev0 : observe u (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) = ⟨plus p.entry 160,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opf100001f u
  have next0 : t1.pc = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 164 := next0
  have ev1 : observe t1 (.bCond .LE 20) = ⟨plus p.entry 164,4,[]⟩ := by simp only [observe,pc1]
  have test1 : (ConditionHolds .LE t1.pstate) = false := by
    change ConditionHolds .LE (AddWithCarry64 (reg u 0) (~~~0#64) true).2 = false
    rw [signedTest,value];exact progress _ good
  let t2 : State := {t1 with pc := plus p.entry 168}
  have take1 : op540000ad t1 = t2 := by
    unfold op540000ad
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.pc = plus p.entry 168 := rfl
  have pc2 : t2.pc = plus p.entry 168 := next1
  have ev2 : observe t2 (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 0) .LSL 0) = ⟨plus p.entry 168,4,[]⟩ := by simp only [observe,pc2]
  let t3 := op8b000294 t2
  have next2 : t3.pc = plus p.entry 172 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.pc = plus p.entry 172 := next2
  have ev3 : observe t3 (.b (-48)) = ⟨plus p.entry 172,4,[]⟩ := by simp only [observe,pc3]
  let t4 := op17fffff4 t3
  have next3 : t4.pc = plus p.entry 124 := by
    change t3.pc+(-48) = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxArm p 160 4 .none,cpu .clock .linuxArm p 164 4 .none,cpu .clock .linuxArm p 168 4 .none,cpu .clock .linuxArm p 172 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨40,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 0) 0 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf100001f_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨41,by decide⟩
      (.bCond .LE 20) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op540000ad_eq _ t1,take1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨42,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 0) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op8b000294_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨43,by decide⟩
      (.b (-48)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op17fffff4_eq _ t3]
    exact .nil _
  refine ⟨t4,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,fun ne => False.elim (ne rfl)⟩,next3,?_,rfl⟩
  change reg u 20 + reg u 0 = _
  rw [idx,value,BitVec.ofNat_add]

end Quic.ShellTime.ARM64
