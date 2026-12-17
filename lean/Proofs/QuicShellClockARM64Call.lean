import Proofs.QuicShellClockARM64Child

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


structure CounterPoint (p : Key) (s t : State) : Prop where
  broad : Frame .windows p s.mem t.mem
  stored : Stored .windows p s t.mem

  arg : reg t 19 = p.arg
  error : reg t 20 = 9
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem counterEntry {l cl : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (bind : CounterImage .arm .clock p cl s.mem.read8) :
    ∃ t, Segment (engine .windows p) p.ret s (Clock.beginPlan p .windowsArm) t ∧
      ShellNow.ARM64.Loaded cl (p.child .clock .arm) t ∧ CounterPoint p s t := by
  have g := e.geometry
  obtain ⟨u,init,h,initPC,arg,before⟩ := setup_windows e
  let t1 := opd2800134 u
  have pc0 : u.pc = plus p.entry 32 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 20) 9 0) = ⟨plus p.entry 32,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op91000260 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 0 false) = ⟨plus p.entry 36,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op97fffea6 t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.bl (-1384)) = ⟨plus p.entry 40,4,Operand.data .clock .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have target : t3.pc = (p.child .clock .arm).entry := by
    change t2.pc+(-1384) = 0x14001cd10#64 + p.slide
    rw [pc2,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x14001d250#64+l.slide+40+(-1384) = 0x14001cd10#64+l.slide
    bv_omega
  have back : (p.child .clock .arm).ret = plus p.entry 44 := childRet e.linked bind

  have ret : reg t3 30 = (p.child .clock .arm).ret := by
    change t2.pc+4 = _
    rw [pc2,back];simp [plus,BitVec.add_assoc]
  have param : reg t3 0 = p.arg := by
    simp [t3,t2,t1,op97fffea6,op91000260,opd2800134,reg,RegFile.write,RegFile.read] at arg ⊢
    exact arg
  refine ⟨t3,?_,loadCounter e bind before ?_ h.live target ret param,
    ⟨h.broad,h.stored,?_,?_,?_,h.vec,h.tp⟩⟩
  rotate_left
  · change u.sp = p.frame .clock .windowsArm - 0
    simpa using h.sp
  · simpa [t3,t2,t1,op97fffea6,op91000260,opd2800134,reg,RegFile.write,RegFile.read] using arg
  · simp [t3,t2,t1,op97fffea6,op91000260,opd2800134,reg,RegFile.write,RegFile.read]
  · simpa [t3,t2,t1,op97fffea6,op91000260,opd2800134,reg,RegFile.write,RegFile.read] using h.x18
  have trail : Segment (engine .windows p) p.ret u
      ((Clock.beginPlan p .windowsArm).drop 8) t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 20) 9 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800134_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 0 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op91000260_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.bl (-1384)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op97fffea6_eq _ t2]
    exact .nil _
  exact init.append trail

end Quic.ShellTime.ARM64
