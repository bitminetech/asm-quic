import Proofs.QuicShellWaitARM64Pair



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

open Quic.ShellWait (millis delay)

theorem convert_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (initPC : u.pc = plus p.entry 108)
    (us : Nat) (ok : us ≤ 60000000) (v : reg u 13 = BitVec.ofNat 64 us)
    (d : reg u 11 = 1000000) (k : reg u 12 = 1000) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.convertPlan p .linuxArm) t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 124 ∧ Timeout p us t.mem := by
  have g := e.geometry
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod u (by rw [h.sp];exact alignedFrame g)
  have w0 : u.mem.canWrite (u.sp+128) 8 = true := by
    rw [h.sp];exact (MemoryFrame.writeable h.broad _ _).trans (e.stackWrite _ _ (g.room 128 8 (by decide) (by decide)))
  have w1 : u.mem.canWrite (u.sp+128+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact (MemoryFrame.writeable h.broad _ _).trans (e.stackWrite _ _ (g.room 136 8 (by decide) (by decide)))
  let t1 := op9acb09af u
  have pc0 : u.pc = plus p.entry 108 := initPC
  have ev0 : observe u (.dataProc2 .W64 .UDIV (.gpr 15) (.gpr 13) (.gpr 11)) = ⟨plus p.entry 108,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0bb5f0 t1
  have pc1 : t1.pc = plus p.entry 112 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MSUB (.gpr 16) (.gpr 15) (.gpr 11) (.gpr 13)) = ⟨plus p.entry 112,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op9b0c7e10 t2
  have pc2 : t2.pc = plus p.entry 116 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc3 .W64 .MADD (.gpr 16) (.gpr 16) (.gpr 12) .xzr) = ⟨plus p.entry 116,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opa90843ef t3
  have pc3 : t3.pc = plus p.entry 120 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.stp .W64 (.gpr 15) (.gpr 16) (.Offset .sp 128)) = ⟨plus p.entry 120,4,Operand.data .wait .linuxArm p (.frame .write 128 16)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus,show t3.sp = u.sp from rfl,h.sp,profile]
  have loc : t4.pc = plus p.entry 124 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 108 4 .none,cpu .wait .linuxArm p 112 4 .none,cpu .wait .linuxArm p 116 4 .none,cpu .wait .linuxArm p 120 4 (.frame .write 128 16)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨27,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 15) (.gpr 13) (.gpr 11)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op9acb09af_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨28,by decide⟩
      (.dataProc3 .W64 .MSUB (.gpr 16) (.gpr 15) (.gpr 11) (.gpr 13)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0bb5f0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨29,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 16) (.gpr 16) (.gpr 12) .xzr) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op9b0c7e10_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨30,by decide⟩
      (.stp .W64 (.gpr 15) (.gpr 16) (.Offset .sp 128)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opa90843ef_eq _ t3 al w0 w1]
    exact .nil _
  have sec : reg t3 15 = BitVec.ofNat 64 (us / 1000000) := by
    change (if reg u 11 == 0 then 0 else reg u 13 / reg u 11) = _
    rw [d,v];exact (ShellWait.parts us ok).1
  have ns : reg t3 16 = BitVec.ofNat 64 (us % 1000000 * 1000) := by
    change (reg u 13 - (if reg u 11 == 0 then 0 else reg u 13 / reg u 11) * reg u 11) * reg u 12 = _
    rw [d,v,k];exact (ShellWait.parts us ok).2.2
  obtain ⟨fr,times⟩ := writeTimeout (m := u.mem) (z := t4.mem) g us _ _ sec ns (by
    change (u.mem.write64 (u.sp+128) (reg t3 15)).write64 (u.sp+128+8) (reg t3 16) = _
    rw [h.sp];rfl)
  exact ⟨t4,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,times⟩

theorem convert_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (initPC : u.pc = plus p.entry 80)
    (us : Nat) (ok : us ≤ 60000000) (v : reg u 13 = BitVec.ofNat 64 us)
    (k : reg u 12 = 1000) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.convertPlan p .macosArm) t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 88 ∧ reg t 23 = BitVec.ofNat 64 (millis us) := by
  have g := e.geometry
  let t1 := op910f9dad u
  have pc0 : u.pc = plus p.entry 80 := initPC
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 13) (.gpr 13) 999 false) = ⟨plus p.entry 80,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9acc09b7 t1
  have pc1 : t1.pc = plus p.entry 84 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc2 .W64 .UDIV (.gpr 23) (.gpr 13) (.gpr 12)) = ⟨plus p.entry 84,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 88 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 80 4 .none,cpu .wait .macosArm p 84 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨20,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 13) (.gpr 13) 999 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910f9dad_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨21,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 23) (.gpr 13) (.gpr 12)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9acc09b7_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_⟩
  change (if reg u 12 == 0 then 0 else (reg u 13+999) / reg u 12) = _
  rw [k,v]
  exact ShellWait.roundMillis us ok

theorem convert_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (initPC : u.pc = plus p.entry 72)
    (us : Nat) (ok : us ≤ 60000000) (v : reg u 13 = BitVec.ofNat 64 us)
    :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.convertPlan p .windowsArm) t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 84 ∧ reg t 23 = BitVec.ofNat 64 (millis us) := by
  have g := e.geometry
  let t1 := op910f9dad u
  have pc0 : u.pc = plus p.entry 72 := initPC
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 13) (.gpr 13) 999 false) = ⟨plus p.entry 72,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opd2807d0c t1
  have pc1 : t1.pc = plus p.entry 76 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) = ⟨plus p.entry 76,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op9acc09b7 t2
  have pc2 : t2.pc = plus p.entry 80 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc2 .W64 .UDIV (.gpr 23) (.gpr 13) (.gpr 12)) = ⟨plus p.entry 80,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 84 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 72 4 .none,cpu .wait .windowsArm p 76 4 .none,cpu .wait .windowsArm p 80 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨18,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 13) (.gpr 13) 999 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910f9dad_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨19,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2807d0c_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨20,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 23) (.gpr 13) (.gpr 12)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op9acc09b7_eq _ t2]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_⟩
  change (reg u 13+999) / 1000 = _
  rw [v]
  exact ShellWait.roundMillis us ok

end Quic.ShellTime.ARM64.WaitProof
