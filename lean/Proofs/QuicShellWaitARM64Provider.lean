import Proofs.QuicShellWaitARM64Linux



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

theorem lowCount (n : Nat) (hn : n ≤ 60000) :
    ((BitVec.ofNat 64 n).setWidth 32).setWidth 64 = BitVec.ofNat 64 n := by

  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

theorem provider_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us : Nat}
    (h : Loop .macos p s w us w.sockets.length 144 u)
    (ok : us ≤ 60000000)  (reply : Word) :
    let q := Query.poll w.sockets (millis us)
    Wait.Block (model .macos) p u ⟨q,.word reply⟩
      (Wait.setupPlan p .macosArm ++ Wait.pollPlan p q .macosArm)
      (fun t => Armed .macos p s w t ∧ t.pc = plus p.entry 160 ∧
        reg t 23 = BitVec.ofNat 64 (millis us) ∧
        (reg t 0).setWidth 32 = reply.setWidth 32) := by
  intro q cs ys post resume
  let t1 := op910183e0 u
  have pc0 : u.pc = plus p.entry 144 := h.loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 144,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op2a1503e1 t1
  have pc1 : t1.pc = plus p.entry 148 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W32 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) = ⟨plus p.entry 148,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op2a1703e2 t2
  have pc2 : t2.pc = plus p.entry 152 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.logicalShift .W32 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0) = ⟨plus p.entry 152,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 156 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 144 4 .none,cpu .wait .macosArm p 148 4 .none,cpu .wait .macosArm p 152 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨36,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910183e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨37,by decide⟩
      (.logicalShift .W32 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op2a1503e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨38,by decide⟩
      (.logicalShift .W32 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op2a1703e2_eq _ t2]
    exact .nil _
  have act : Armed .macos p s w t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩
  have len := input.permitted.1
  have ptr : (args t3).a0 = Wait.arrayBase .macosArm p := by
    change u.sp+96 = _
    rw [h.sp];rfl
  have count : (args t3).a1 = BitVec.ofNat 64 w.sockets.length := by
    change ((reg u 21).setWidth 32).setWidth 64 = _
    rw [h.count];exact lowCount _ (by omega)
  have delay : reg u 23 = BitVec.ofNat 64 (millis us) := h.timed
  have ms : (args t3).a2 = BitVec.ofNat 64 (millis us) := by
    change ((reg u 23).setWidth 32).setWidth 64 = _
    rw [delay];exact lowCount _ (by unfold millis;omega)
  have d1 : Allowed .macos p t3 (array .macos t3 .second) := by
    change Allowed .macos p t3 ⟨(args t3).a0,8*(args t3).a1.toNat⟩
    rw [ptr,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact allowedRows e act.toStable len
  have d2 : Allowed .macos p t3 (interval .macos t3) := allowedEmpty
  obtain ⟨t,call,xfer⟩ := transfer_macos_1 e act loc q rfl
    (by
      skip
      refine ⟨rfl,rfl,ptr,count,ms,?_⟩
      rw [ptr]
      exact fun i hi => h.rows i hi hi) (allowedPair d1 d2)
  have within : ∀ v, Wait.touched .macosArm .second (args t) v → transient .macos p v := by
    rw [xfer.params]
    exact fun v hit => hit.elim (d1.2 v) (d2.2 v)
  refine (run.append call).thenRun (ys := .native none .second q :: ys) ?_
  refine .invoke xfer.early xfer.gate xfer.call.ready (wordPossible _ _ reply) ?_
  intro v r
  change Reply .macos p t .second (.word reply) v at r
  obtain ⟨after,atPC⟩ := xfer.call.after e.geometry r within
  apply resume v
  refine ⟨after,atPC,?_,?_⟩
  · exact (r.keep.1 23 (by decide) (by decide)).trans (xfer.delay.trans delay)
  · exact congrArg (BitVec.setWidth 32) (show reg v 0 = reply from r.result)

theorem provider_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us : Nat}
    (h : Loop .windows p s w us w.sockets.length 144 u)
    (ok : us ≤ 60000000) (nonempty : w.sockets ≠ []) (reply : Word) :
    let q := Query.wsaPoll w.sockets (millis us)
    Wait.Block (model .windows) p u ⟨q,.word reply⟩
      (Wait.setupPlan p .windowsArm ++ Wait.pollPlan p q .windowsArm)
      (fun t => Armed .windows p s w t ∧ t.pc = plus p.entry 160 ∧
        reg t 23 = BitVec.ofNat 64 (millis us) ∧
        (reg t 0).setWidth 32 = reply.setWidth 32) := by
  intro q cs ys post resume
  let t1 := op910183e0 u
  have pc0 : u.pc = plus p.entry 144 := h.loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 144,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op2a1503e1 t1
  have pc1 : t1.pc = plus p.entry 148 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W32 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) = ⟨plus p.entry 148,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op2a1703e2 t2
  have pc2 : t2.pc = plus p.entry 152 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.logicalShift .W32 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0) = ⟨plus p.entry 152,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 156 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 144 4 .none,cpu .wait .windowsArm p 148 4 .none,cpu .wait .windowsArm p 152 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨36,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910183e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨37,by decide⟩
      (.logicalShift .W32 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op2a1503e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨38,by decide⟩
      (.logicalShift .W32 .ORR (.gpr 2) .xzr (.gpr 23) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op2a1703e2_eq _ t2]
    exact .nil _
  have act : Armed .windows p s w t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩
  have len := input.permitted.1
  have ptr : (args t3).a0 = Wait.arrayBase .windowsArm p := by
    change u.sp+96 = _
    rw [h.sp];rfl
  have count : (args t3).a1 = BitVec.ofNat 64 w.sockets.length := by
    change ((reg u 21).setWidth 32).setWidth 64 = _
    rw [h.count];exact lowCount _ (by omega)
  have delay : reg u 23 = BitVec.ofNat 64 (millis us) := h.timed
  have ms : (args t3).a2 = BitVec.ofNat 64 (millis us) := by
    change ((reg u 23).setWidth 32).setWidth 64 = _
    rw [delay];exact lowCount _ (by unfold millis;omega)
  have d1 : Allowed .windows p t3 (array .windows t3 .first) := by
    change Allowed .windows p t3 ⟨(args t3).a0,16*(args t3).a1.toNat⟩
    rw [ptr,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact allowedRows e act.toStable len
  have d2 : Allowed .windows p t3 (interval .windows t3) := allowedEmpty
  obtain ⟨t,call,xfer⟩ := transfer_windows_1 e act loc q rfl
    (by
      skip
      refine ⟨rfl,rfl,nonempty,ptr,count,ms,?_⟩
      rw [ptr]
      exact fun i hi => h.rows i hi hi) (allowedPair d1 d2)
  have within : ∀ v, Wait.touched .windowsArm .first (args t) v → transient .windows p v := by
    rw [xfer.params]
    exact fun v hit => hit.elim (d1.2 v) (d2.2 v)
  refine (run.append call).thenRun (ys := .native none .first q :: ys) ?_
  refine .invoke xfer.early xfer.gate xfer.call.ready (wordPossible _ _ reply) ?_
  intro v r
  change Reply .windows p t .first (.word reply) v at r
  obtain ⟨after,atPC⟩ := xfer.call.after e.geometry r within
  apply resume v
  refine ⟨after,atPC,?_,?_⟩
  · exact (r.keep.1 23 (by decide) (by decide)).trans (xfer.delay.trans delay)
  · exact r.result

end Quic.ShellTime.ARM64.WaitProof
