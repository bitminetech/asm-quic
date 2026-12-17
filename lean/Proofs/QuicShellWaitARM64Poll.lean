import Proofs.QuicShellWaitARM64Grant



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


def request (w : Resources) (us : Nat) := Query.ppoll w.sockets (us/1000000) (us%1000000*1000)

theorem pollQuery {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us : Nat}
    (h : Loop .linux p s w us w.sockets.length 180 u) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.setupPlan p .linuxArm) t ∧
      Stable .linux p s t ∧ t.pc = plus p.entry 204 ∧
      Calling .linux p w s t .kernel (request w us) ∧
      ∀ v, Wait.touched .linuxArm .kernel (args t) v → transient .linux p v := by
  have g := e.geometry
  let t1 := op910183e0 u
  have pc0 : u.pc = plus p.entry 180 := h.loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 180,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opaa1503e1 t1
  have pc1 : t1.pc = plus p.entry 184 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) = ⟨plus p.entry 184,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910203e2 t2
  have pc2 : t2.pc = plus p.entry 188 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 188,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opd2800003 t3
  have pc3 : t3.pc = plus p.entry 192 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 3) 0 0) = ⟨plus p.entry 192,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opd2800104 t4
  have pc4 : t4.pc = plus p.entry 196 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 4) 8 0) = ⟨plus p.entry 196,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opd2800928 t5
  have pc5 : t5.pc = plus p.entry 200 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W64 .MOVZ (.gpr 8) 73 0) = ⟨plus p.entry 200,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.pc = plus p.entry 204 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 180 4 .none,cpu .wait .linuxArm p 184 4 .none,cpu .wait .linuxArm p 188 4 .none,cpu .wait .linuxArm p 192 4 .none,cpu .wait .linuxArm p 196 4 .none,cpu .wait .linuxArm p 200 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨45,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910183e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨46,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 21) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1503e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨47,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910203e2_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨48,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 3) 0 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd2800003_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨49,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 4) 8 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd2800104_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨50,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 73 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opd2800928_eq _ t5]
    exact .nil _
  have st : Stable .linux p s t6 := ⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩
  have ptr : (args t6).a0 = Wait.arrayBase .linuxArm p := by
    change u.sp + 96 = _
    rw [h.sp];rfl
  have dest : (args t6).a2 = Wait.timeout .linuxArm p := by
    change u.sp + 128 = _
    rw [h.sp];rfl
  have count : (args t6).a1 = BitVec.ofNat 64 w.sockets.length := h.count
  have countNat : (args t6).a1.toNat = w.sockets.length := by
    have len := input.permitted.1
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have d1 : Allowed .linux p t6 (array .linux t6 .kernel) := by
    change Allowed .linux p t6 ⟨(args t6).a0,8*(args t6).a1.toNat⟩
    rw [ptr,countNat];exact allowedRows e st input.permitted.1
  have d2 : Allowed .linux p t6 (interval .linux t6) := by
    change Allowed .linux p t6 ⟨(args t6).a2,16⟩
    rw [dest]
    exact allowedStack e st 128 16 (by decide) (by decide)
  have ready : Ready .linux p t6 .kernel (request w us) := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,
      allowedPair d1 d2,rfl,rfl,rfl,ptr,count,dest,rfl,rfl,?_,?_,?_⟩
    · change t6.pc+4 = plus p.entry 208
      rw [loc];simp [plus,BitVec.add_assoc]
    · change t6.mem.read64 (args t6).a2 = _
      rw [dest];exact (show Timeout p us u.mem from h.timed).1
    · change t6.mem.read64 ((args t6).a2+8) = _
      rw [dest];exact (show Timeout p us u.mem from h.timed).2
    · rw [ptr];exact fun i hi => h.rows i hi hi
  refine ⟨t6,run,st,loc,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,
    h.x18,h.vec,h.tp⟩,?_⟩
  exact fun v hit => hit.elim (d1.2 v) (d2.2 v)

end Quic.ShellTime.ARM64.WaitProof
