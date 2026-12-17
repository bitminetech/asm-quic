import Proofs.QuicShellWaitARM64Return
import Proofs.QuicShellClockMicros
import Proofs.QuicShellWaitARM64Mac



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




theorem divideTime (x d : Word) :
    x / d = BitVec.ofNat 64 (x.toNat / d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]


theorem readLinux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (sample : Monotonic .linux) (now : Word) (input : FirstLinux p s w sample u)
    (value : sample.read = some now) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.readPlan p .linuxArm) t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 84 ∧
      reg t 11 = 1000000 ∧ reg t 12 = 1000 ∧ reg t 9 = now := by
  obtain ⟨h,initPC,ts,secs,nanos,read⟩ := input
  have eq := Option.some.inj (read.symm.trans value)
  have g := e.geometry
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod u (by rw [h.sp];exact alignedFrame g)
  have r0 : u.mem.canRead (u.sp+144) 8 = true := by
    rw [h.sp];exact h.broad.readable _ _ (e.stackRead _ _ (g.room 144 8 (by decide) (by decide)))
  have r1 : u.mem.canRead (u.sp+144+8) 8 = true := by
    rw [h.sp,BitVec.add_assoc]
    exact h.broad.readable _ _ (e.stackRead _ _ (g.room 152 8 (by decide) (by decide)))
  let t1 := opa9492be9 u
  have pc0 : u.pc = plus p.entry 56 := initPC
  have ev0 : observe u (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 144)) = ⟨plus p.entry 56,4,Operand.data .wait .linuxArm p (.frame .read 144 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,h.sp,profile]
  let t2 := opd288480b t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 11) 16960 0) = ⟨plus p.entry 60,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf2a001eb t2
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVK (.gpr 11) 15 16) = ⟨plus p.entry 64,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op9b0b7d29 t3
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 11) .xzr) = ⟨plus p.entry 68,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opd2807d0c t4
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) = ⟨plus p.entry 72,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op9acc094a t5
  have pc5 : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 10) (.gpr 12)) = ⟨plus p.entry 76,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op8b0a0129 t6
  have pc6 : t6.pc = plus p.entry 80 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have loc : t7.pc = plus p.entry 84 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 56 4 (.frame .read 144 16),cpu .wait .linuxArm p 60 4 .none,cpu .wait .linuxArm p 64 4 .none,cpu .wait .linuxArm p 68 4 .none,cpu .wait .linuxArm p 72 4 .none,cpu .wait .linuxArm p 76 4 .none,cpu .wait .linuxArm p 80 4 .none] t7 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨14,by decide⟩
      (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 144)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opa9492be9_eq _ u al r0 r1]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨15,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 11) 16960 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd288480b_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨16,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 11) 15 16) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf2a001eb_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨17,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 11) .xzr) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op9b0b7d29_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨18,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opd2807d0c_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨19,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 10) (.gpr 12)) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op9acc094a_eq _ t5]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨20,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [op8b0a0129_eq _ t6]
    exact .nil _
  refine ⟨t7,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,?_,?_⟩
  · simp [t7,op8b0a0129,t6,op9acc094a,t5,opd2807d0c,t4,op9b0b7d29,t3,opf2a001eb,
      t2,opd288480b,t1,opa9492be9,reg,RegFile.read,RegFile.write]
  · simp [t7,op8b0a0129,t6,op9acc094a,t5,opd2807d0c,reg,RegFile.read,RegFile.write]
  have r7 : reg t7 9 = u.mem.read64 (u.sp+144) * 1000000 + u.mem.read64 (u.sp+144+8) / 1000 := by
    simp [t7,op8b0a0129,t6,op9acc094a,t5,opd2807d0c,t4,op9b0b7d29,t3,opf2a001eb,
      t2,opd288480b,t1,opa9492be9,reg,RegFile.read,RegFile.write]
  rw [r7,h.sp,show p.frame .wait (profile .linux)+144 = Wait.scratch .linuxArm p by rfl,
    secs,nanos,Clock.microsCalc]
  exact eq

theorem readMac {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (sample : Monotonic .macos) (now : Word) (input : FirstMac p s w sample u)
    (value : sample.read = some now) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.readPlan p .macosArm) t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 56 ∧
      reg t 9 = now ∧ reg t 12 = 1000 := by
  obtain ⟨h,initPC,rfl⟩ := input
  rw [Monotonic.read] at value
  split at value
  · contradiction
  have eq := Option.some.inj value
  let t1 := opd2807d0c u
  have pc0 : u.pc = plus p.entry 48 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) = ⟨plus p.entry 48,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9acc0809 t1
  have pc1 : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc2 .W64 .UDIV (.gpr 9) (.gpr 0) (.gpr 12)) = ⟨plus p.entry 52,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 56 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 48 4 .none,cpu .wait .macosArm p 52 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2807d0c_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 9) (.gpr 0) (.gpr 12)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9acc0809_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,rfl⟩
  exact (divideTime (reg u 0) 1000).trans eq

theorem readWin {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (now : Word) (input : Returned p s w now u) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.readPlan p .windowsArm) t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 48 ∧ reg t 13 = now := by
  obtain ⟨h,initPC,value⟩ := input
  have g := e.geometry
  have al := Quic.StreamAdvance.ARM64.spAligned_of_mod u (by rw [h.sp];exact alignedFrame g)
  have r0 : u.mem.canRead (u.sp+96) 8 = true := by
    rw [h.sp];exact h.broad.readable _ _ (e.stackRead _ _ (g.room 96 8 (by decide) (by decide)))
  let t1 := opf94033ed u
  have pc0 : u.pc = plus p.entry 44 := initPC
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 13) (.Offset .sp 96)) = ⟨plus p.entry 44,4,Operand.data .wait .windowsArm p (.frame .read 96 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,h.sp,profile]
  have loc : t1.pc = plus p.entry 48 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 44 4 (.frame .read 96 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨11,by decide⟩
      (.ldr .W64 .X64 false (.gpr 13) (.Offset .sp 96)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94033ed_eq _ u al r0]
    exact .nil _
  refine ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_⟩
  change u.mem.read64 (u.sp+96) = _
  rw [h.sp];exact value

end Quic.ShellTime.ARM64.WaitProof
