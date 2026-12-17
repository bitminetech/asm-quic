import Proofs.QuicShellClockARM64Calc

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
set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem Active.afterStore {a v : Word} (h : Active os p s {u with mem := u.mem.write64 a v})
    (m : t.mem = u.mem.write64 a v)
    (live : t.status = .Running)
    (sp : t.sp = u.sp) (arg : reg t 19 = p.arg)
    (keep : reg t 18 = reg u 18 ∧ t.vregs = u.vregs ∧ t.tpidrEl0 = u.tpidrEl0)
    (lin : os = .linux) : Active os p s t := by
  refine ⟨⟨?_,?_,live,sp.trans h.sp,keep.1.trans h.x18,?_,keep.2.2.trans h.tp⟩,
    arg,fun ne => False.elim (ne lin)⟩
  · rw [m];exact h.broad
  · rw [m];exact h.stored
  · rw [keep.2.1];exact h.vec

theorem nowOutput {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (now : Word) (input : FirstLinux p s now u) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 56 4 (.frame .read 96 16),cpu .clock .linuxArm p 60 4 .none,cpu .clock .linuxArm p 64 4 .none,cpu .clock .linuxArm p 68 4 .none,cpu .clock .linuxArm p 72 4 .none,cpu .clock .linuxArm p 76 4 .none,cpu .clock .linuxArm p 80 4 .none,cpu .clock .linuxArm p 84 4 (.buffer .write 0 8)] t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 88 ∧ t.mem.read64 p.arg = now := by
  obtain ⟨h,initPC,sample,secs,nanos,value⟩ := input
  have g := e.geometry
  obtain ⟨al,r0,r1,w0,w1⟩ := timeGrants e h
  let t1 := opa9462be9 u
  have pc0 : u.pc = plus p.entry 56 := initPC
  have ev0 : observe u (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 96)) = ⟨plus p.entry 56,4,Operand.data .clock .linuxArm p (.frame .read 96 16)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> simp [plus,h.sp,profile]
  let t2 := opd288480b t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 11) 16960 0) = ⟨plus p.entry 60,4,Operand.data .clock .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf2a001eb t2
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVK (.gpr 11) 15 16) = ⟨plus p.entry 64,4,Operand.data .clock .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op9b0b7d29 t3
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 11) .xzr) = ⟨plus p.entry 68,4,Operand.data .clock .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opd2807d0c t4
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.moveWide .W64 .MOVZ (.gpr 12) 1000 0) = ⟨plus p.entry 72,4,Operand.data .clock .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op9acc094a t5
  have pc5 : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 10) (.gpr 12)) = ⟨plus p.entry 76,4,Operand.data .clock .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op8b0a0129 t6
  have pc6 : t6.pc = plus p.entry 80 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 80,4,Operand.data .clock .linuxArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := opf9000269 t7
  have pc7 : t7.pc = plus p.entry 84 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.str .X64 (.gpr 9) (.Offset (.gpr 19) 0)) = ⟨plus p.entry 84,4,Operand.data .clock .linuxArm p (.buffer .write 0 8)⟩ := by
    simp [observe,pc7,Operand.data,State.readReg64,MemWidth.bytes] <;> simp [plus,show t7.regs.read 19#5 = p.arg from h.arg]
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 56 4 (.frame .read 96 16),cpu .clock .linuxArm p 60 4 .none,cpu .clock .linuxArm p 64 4 .none,cpu .clock .linuxArm p 68 4 .none,cpu .clock .linuxArm p 72 4 .none,cpu .clock .linuxArm p 76 4 .none,cpu .clock .linuxArm p 80 4 .none,cpu .clock .linuxArm p 84 4 (.buffer .write 0 8)] t8 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨14,by decide⟩
      (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 96)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opa9462be9_eq _ u al r0 r1]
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
    refine congrStep (bodyStep (t := t7) e h.broad ⟨21,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 19) 0)) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [opf9000269_eq _ t7 w0]
    exact .nil _
  have out : t8.mem = u.mem.write64 p.arg now := by
    have r7 : reg t7 9 = u.mem.read64 (u.sp+96) * 1000000 + u.mem.read64 (u.sp+96+8) / 1000 := by
      simp [t7,op8b0a0129,t6,op9acc094a,t5,opd2807d0c,t4,op9b0b7d29,t3,opf2a001eb,
        t2,opd288480b,t1,opa9462be9,reg,RegFile.read,RegFile.write]
    change u.mem.write64 (reg t7 19+0) (reg t7 9) = _
    rw [r7,show reg t7 19 = reg u 19 from rfl]
    rw [h.arg,h.sp,show p.frame .clock (profile .linux)+96 = Clock.scratch .linuxArm p by rfl,
      secs,nanos,Clock.microsCalc,value]
    simp [Timespec.micros]
  have loc : t8.pc = plus p.entry 88 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  obtain ⟨act,seen⟩ := storeNow g h now
  have final : Active .linux p s t8 :=
    Active.afterStore act out h.live rfl h.arg ⟨rfl,rfl,rfl⟩ rfl
  exact ⟨t8,run,final,loc,by rw [out];exact seen⟩

theorem unixOutput {l : Load .linuxArm} (e : Loaded .clock .linux l p s)
    (now : Word) (unix : Word) (input : SecondLinux p s now unix u) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.randomSetupPlan p .linuxArm) t ∧
      Filling .linux p s now unix [] t := by
  obtain ⟨h,initPC,kept,secs⟩ := input
  have g := e.geometry
  obtain ⟨al,r0,r1,w0,w1⟩ := timeGrants e h
  let t1 := opf94033e9 u
  have pc0 : u.pc = plus p.entry 112 := initPC
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 96)) = ⟨plus p.entry 112,4,Operand.data .clock .linuxArm p (.frame .read 96 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> simp [plus,h.sp,profile]
  let t2 := opf9000669 t1
  have pc1 : t1.pc = plus p.entry 116 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 116,4,Operand.data .clock .linuxArm p (.buffer .write 8 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes] <;> simp [plus,show t1.regs.read 19#5 = p.arg from h.arg]
  let t3 := opd2800014 t2
  have pc2 : t2.pc = plus p.entry 120 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 20) 0 0) = ⟨plus p.entry 120,4,Operand.data .clock .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  obtain ⟨act,seen,back⟩ := storeUnix g h unix
  have out : t2.mem = u.mem.write64 (p.arg+8) unix := by
    change u.mem.write64 (reg u 19+8) (u.mem.read64 (u.sp+96)) = _
    rw [h.arg,h.sp]
    rw [show p.frame .clock (profile .linux)+96 = Clock.scratch .linuxArm p by rfl,secs]
  have broad2 : Frame .linux p s.mem t2.mem := by rw [out];exact act.broad
  have run : Segment (engine .linux p) p.ret u (Clock.randomSetupPlan p .linuxArm) t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨28,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 96)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94033e9_eq _ u al r0]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨29,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf9000669_eq _ t1 w1]
    refine congrStep (bodyStep (t := t2) e broad2 ⟨30,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 20) 0 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800014_eq _ t2]
    exact .nil _
  have stored : t3.mem = t2.mem := rfl
  have loc : t3.pc = plus p.entry 124 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have final : Active .linux p s t3 :=
    Active.afterStore act out h.live rfl h.arg ⟨rfl,rfl,rfl⟩ rfl
  refine ⟨t3,run,⟨final,?_,fun _ => rfl,?_,?_,?_⟩⟩
  · simpa [loopPC] using loc
  · rw [stored,out,back];exact kept
  · rw [stored,out];exact seen
  · intro i hi;cases hi

end Quic.ShellTime.ARM64
