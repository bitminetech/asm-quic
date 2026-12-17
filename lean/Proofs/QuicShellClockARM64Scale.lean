import Proofs.QuicShellClockARM64Stamp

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
set_option maxHeartbeats 520000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem divideTime (x d : Word) :
    x / d = BitVec.ofNat 64 (x.toNat / d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

theorem filetimeSeconds (x : Word) (modern : epoch ≤ x.toNat) :
    (x - 116444736000000000) / 10000000 =
      BitVec.ofNat 64 ((x.toNat-epoch) / 10000000) := by
  have sub : (x-116444736000000000).toNat = x.toNat-epoch := by
    unfold epoch at *
    rw [BitVec.toNat_sub]
    change (2^64 - 116444736000000000 + x.toNat) % 2^64 = _
    omega
  rw [divideTime,sub];rfl

theorem MacFirst.convert {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (now : Word) (input : MacFirst p s now u) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 48 4 .none,cpu .clock .macosArm p 52 4 .none,cpu .clock .macosArm p 56 4 (.buffer .write 0 8)] t ∧
      Active .macos p s t ∧ t.pc = plus p.entry 60 ∧ t.mem.read64 p.arg = now := by
  obtain ⟨h,initPC,val⟩ := input
  have g := e.geometry
  have permit : u.mem.canWrite (reg u 19+0) 8 = true := by
    rw [h.arg]
    simp only [show p.arg+(0:Word) = p.arg by simp]
    exact (MemoryFrame.writeable h.broad _ _).trans (e.contextWrite rfl _ _
      ⟨Nat.le_refl _,Nat.add_le_add_left (show 8 ≤ 48 by decide) _⟩)
  let t1 := opd2807d09 u
  have pc0 : u.pc = plus p.entry 48 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 9) 1000 0) = ⟨plus p.entry 48,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9ac90800 t1
  have pc1 : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc2 .W64 .UDIV (.gpr 0) (.gpr 0) (.gpr 9)) = ⟨plus p.entry 52,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9000260 t2
  have pc2 : t2.pc = plus p.entry 56 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .X64 (.gpr 0) (.Offset (.gpr 19) 0)) = ⟨plus p.entry 56,4,Operand.data .clock .macosArm p (.buffer .write 0 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes] <;> simp [plus,show t2.regs.read 19#5 = p.arg from h.arg]
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 48 4 .none,cpu .clock .macosArm p 52 4 .none,cpu .clock .macosArm p 56 4 (.buffer .write 0 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 1000 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2807d09_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 0) (.gpr 0) (.gpr 9)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9ac90800_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨14,by decide⟩
      (.str .X64 (.gpr 0) (.Offset (.gpr 19) 0)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9000260_eq _ t2 permit]
    exact .nil _
  have result : reg t2 0 = now := by
    have action : reg t2 0 = reg u 0 / 1000 := by
      simp [t2,t1,opd2807d09,op9ac90800,reg,RegFile.read,RegFile.write]
    rw [action]
    rw [divideTime];exact val
  have out : t3.mem = u.mem.write64 p.arg now := by
    change u.mem.write64 (reg t2 19+0) (reg t2 0) = _
    rw [show reg t2 19 = p.arg from h.arg,result] <;> simp
  have loc : t3.pc = plus p.entry 60 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  obtain ⟨act,seen⟩ := storeNow g h now
  have active : Active .macos p s t3 := by
    refine ⟨⟨?_,?_,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩
    · rw [out];exact act.broad
    · rw [out];exact act.stored
  exact ⟨t3,run,active,loc,by rw [out];exact seen⟩

theorem MacSecond.convert {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (now unix : Word) (input : MacSecond p s now unix u) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.randomSetupPlan p .macosArm) t ∧
      Filling .macos p s now unix [] t := by
  obtain ⟨h,initPC,kept,val⟩ := input
  have g := e.geometry
  have permit : u.mem.canWrite (reg u 19+8) 8 = true := by
    rw [h.arg]

    exact (MemoryFrame.writeable h.broad _ _).trans (e.contextWrite rfl _ _
      (inside_offset g.buffer (d := 8) (w := 8) (by change _ ≤ 48;decide) (by decide)))
  let t1 := opd2994009 u
  have pc0 : u.pc = plus p.entry 72 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 9) 51712 0) = ⟨plus p.entry 72,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf2a77349 t1
  have pc1 : t1.pc = plus p.entry 76 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVK (.gpr 9) 15258 16) = ⟨plus p.entry 76,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op9ac90800 t2
  have pc2 : t2.pc = plus p.entry 80 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc2 .W64 .UDIV (.gpr 0) (.gpr 0) (.gpr 9)) = ⟨plus p.entry 80,4,Operand.data .clock .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9000660 t3
  have pc3 : t3.pc = plus p.entry 84 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .X64 (.gpr 0) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 84,4,Operand.data .clock .macosArm p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes] <;> simp [plus,show t3.regs.read 19#5 = p.arg from h.arg]
  have run : Segment (engine .macos p) p.ret u (Clock.randomSetupPlan p .macosArm) t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨18,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 51712 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2994009_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨19,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 9) 15258 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf2a77349_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨20,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 0) (.gpr 0) (.gpr 9)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op9ac90800_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨21,by decide⟩
      (.str .X64 (.gpr 0) (.Offset (.gpr 19) 8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9000660_eq _ t3 permit]
    exact .nil _
  have result : reg t3 0 = unix := by
    have action : reg t3 0 = reg u 0 / 1000000000 := by
      simp [t3,t2,t1,opd2994009,opf2a77349,op9ac90800,reg,RegFile.read,RegFile.write]
    rw [action]
    rw [divideTime];exact val
  have out : t4.mem = u.mem.write64 (p.arg+8) unix := by
    change u.mem.write64 (reg t3 19+8) (reg t3 0) = _
    rw [show reg t3 19 = p.arg from h.arg,result] <;> simp
  have loc : t4.pc = plus p.entry 88 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  obtain ⟨act,seen,old⟩ := storeUnix g h unix
  have active : Active .macos p s t4 := by
    refine ⟨⟨?_,?_,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩
    · rw [out];exact act.broad
    · rw [out];exact act.stored
  refine ⟨t4,run,⟨active,?_,(fun he => by cases he),?_,?_,?_⟩⟩
  · simpa [loopPC] using loc
  · rw [out,old];exact kept
  · rw [out];exact seen
  · intro i hi;cases hi


theorem stamp0 {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.pc = plus p.entry 52)  :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 52 4 (.frame .read 96 8),cpu .clock .windowsArm p 56 4 .none,cpu .clock .windowsArm p 60 4 .none] t ∧
      Active .windows p s t ∧ t.pc = plus p.entry 64 ∧ t.mem = u.mem ∧ reg t 9 = u.mem.read64 (u.sp+96) ∧ reg t 10 = 3577643008 := by
  have g := e.geometry
  have aligned : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canRead (u.sp+96) 8 = true := by
    rw [h.sp];exact h.broad.readable _ _ (e.stackRead _ _ (winRoom g).1)
  let t1 := opf94033e9 u
  have pc0 : u.pc = plus p.entry 52 := atPC
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 96)) = ⟨plus p.entry 52,4,Operand.data .clock .windowsArm p (.frame .read 96 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes] <;> simp [plus,h.sp,profile]
  let t2 := opd290000a t1
  have pc1 : t1.pc = plus p.entry 56 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 10) 32768 0) = ⟨plus p.entry 56,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf2baa7ca t2
  have pc2 : t2.pc = plus p.entry 60 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVK (.gpr 10) 54590 16) = ⟨plus p.entry 60,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have run : Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 52 4 (.frame .read 96 8),cpu .clock .windowsArm p 56 4 .none,cpu .clock .windowsArm p 60 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨13,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 96)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94033e9_eq _ u aligned grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨14,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 32768 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd290000a_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨15,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 10) 54590 16) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf2baa7ca_eq _ t2]
    exact .nil _
  have loc : t3.pc = plus p.entry 64 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,loc,rfl,?_⟩

  simp [t3,t2,t1,opf94033e9,opd290000a,opf2baa7ca,reg,RegFile.read,RegFile.write]

theorem stamp1 {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.pc = plus p.entry 64) (k : reg u 10 = 3577643008) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 64 4 .none,cpu .clock .windowsArm p 68 4 .none,cpu .clock .windowsArm p 72 4 .none] t ∧
      Active .windows p s t ∧ t.pc = plus p.entry 76 ∧ t.mem = u.mem ∧ reg t 9 = reg u 9 - 116444736000000000 := by
  have g := e.geometry
  let t1 := opf2d63bca u
  have pc0 : u.pc = plus p.entry 64 := atPC
  have ev0 : observe u (.moveWide .W64 .MOVK (.gpr 10) 45534 32) = ⟨plus p.entry 64,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf2e033aa t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVK (.gpr 10) 413 48) = ⟨plus p.entry 68,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opcb0a0129 t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) = ⟨plus p.entry 72,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have run : Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 64 4 .none,cpu .clock .windowsArm p 68 4 .none,cpu .clock .windowsArm p 72 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 10) 45534 32) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf2d63bca_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 10) 413 48) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf2e033aa_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opcb0a0129_eq _ t2]
    exact .nil _
  have loc : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,loc,rfl,?_⟩
  simp [reg,RegFile.read] at k
  simp [t3,t2,t1,opf2d63bca,opf2e033aa,opcb0a0129,reg,RegFile.read,RegFile.write,k]

theorem stamp2 {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.pc = plus p.entry 76)  :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 76 4 .none,cpu .clock .windowsArm p 80 4 .none,cpu .clock .windowsArm p 84 4 .none] t ∧
      Active .windows p s t ∧ t.pc = plus p.entry 88 ∧ t.mem = u.mem ∧ reg t 9 = reg u 9 / 10000000 := by
  have g := e.geometry
  let t1 := opd292d00a u
  have pc0 : u.pc = plus p.entry 76 := atPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 38528 0) = ⟨plus p.entry 76,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf2a0130a t1
  have pc1 : t1.pc = plus p.entry 80 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVK (.gpr 10) 152 16) = ⟨plus p.entry 80,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op9aca0929 t2
  have pc2 : t2.pc = plus p.entry 84 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc2 .W64 .UDIV (.gpr 9) (.gpr 9) (.gpr 10)) = ⟨plus p.entry 84,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have run : Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 76 4 .none,cpu .clock .windowsArm p 80 4 .none,cpu .clock .windowsArm p 84 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨19,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 38528 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd292d00a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨20,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 10) 152 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf2a0130a_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨21,by decide⟩
      (.dataProc2 .W64 .UDIV (.gpr 9) (.gpr 9) (.gpr 10)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op9aca0929_eq _ t2]
    exact .nil _
  have loc : t3.pc = plus p.entry 88 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,loc,rfl,?_⟩

  simp [t3,t2,t1,opd292d00a,opf2a0130a,op9aca0929,reg,RegFile.read,RegFile.write]

theorem WinSecond.convert {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (now unix : Word) (input : WinSecond p s now unix u) :
    ∃ t, Segment (engine .windows p) p.ret u (Clock.randomSetupPlan p .windowsArm) t ∧
      Filling .windows p s now unix [] t := by
  obtain ⟨h,init,kept,ft,readFT,modern,val⟩ := input
  have g := e.geometry
  obtain ⟨a,s0,ha,p0,m0,first,k⟩ := stamp0 e h init
  obtain ⟨b,s1,hb,p1,m1,sub⟩ := stamp1 e ha p0 k
  obtain ⟨v,s2,hv,p2,m2,scaled⟩ := stamp2 e hb p1
  have result : reg v 9 = unix := by
    have seen : u.mem.read64 (u.sp+96) = ft := by rw [h.sp];exact readFT
    rw [scaled,sub,first,seen,filetimeSeconds ft modern,val]
  let t := opf9000669 v
  have grant : v.mem.canWrite (reg v 19+8) 8 = true := by
    rw [hv.arg]
    exact (MemoryFrame.writeable hv.broad _ _).trans (e.contextWrite rfl _ _
      (inside_offset g.buffer (d := 8) (w := 8) (by change _ ≤ 48;decide) (by decide)))
  have store : Segment (engine .windows p) p.ret v [cpu .clock .windowsArm p 88 4 (.buffer .write 8 8)] t := by
    have obs : observe v (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) =
        ⟨plus p.entry 88,4,Operand.data .clock .windowsArm p (.buffer .write 8 8)⟩ := by
      simp [observe,p2,Operand.data,State.readReg64,MemWidth.bytes,plus,show v.regs.read 19#5 = p.arg from hv.arg]
    refine congrStep (bodyStep (t := v) e hv.broad ⟨22,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) p2 hv.live (by intro h;cases h) ?_) obs
    rw [opf9000669_eq _ v grant];exact .nil _
  have loc : t.pc = plus p.entry 92 := by
    change v.pc+4 = _
    rw [p2];simp [plus,BitVec.add_assoc]
  have out : t.mem = v.mem.write64 (p.arg+8) unix := by
    change v.mem.write64 (reg v 19+8) (reg v 9) = _
    rw [hv.arg,result]
  obtain ⟨act,seen,old⟩ := storeUnix g hv unix
  have active : Active .windows p s t := by
    refine ⟨⟨?_,?_,hv.live,hv.sp,hv.x18,hv.vec,hv.tp⟩,hv.arg,hv.error⟩
    · rw [out];exact act.broad
    · rw [out];exact act.stored
  refine ⟨t,s0.append (s1.append (s2.append store)),⟨active,?_,(fun he => by cases he),?_,?_,?_⟩⟩
  · simpa [loopPC] using loc
  · rw [out,old,m2,m1,m0];exact kept
  · rw [out];exact seen
  · intro i hi;cases hi

end Quic.ShellTime.ARM64
