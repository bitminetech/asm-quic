import Proofs.QuicShellWaitARM64Deadline

namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (Resources)
variable {w : Resources}

structure CounterPoint (p : Key) (w : Resources) (s t : State) : Prop where
  broad : Frame .windows p s.mem t.mem
  stored : Stored .windows p s t.mem

  arg : reg t 19 = p.arg
  deadline : reg t 20 = w.deadline
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem counterEntry {l cl : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w)
    (bind : CounterImage .arm .wait p cl s.mem.read8) :
    ∃ t, Segment (engine .windows p) p.ret s (Wait.beginPlan p .windowsArm) t ∧
      ShellNow.ARM64.Loaded cl (p.child .wait .arm) t ∧ CounterPoint p w s t := by
  have g := e.geometry
  obtain ⟨u,init,h,initPC⟩ := arm_windows e input
  let t2 := op910183e0 u
  have pc1 : u.pc = plus p.entry 36 := initPC
  have ev1 : observe u (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 36,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op97fffee6 t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change u.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.bl (-1128)) = ⟨plus p.entry 40,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have target : t3.pc = (p.child .wait .arm).entry := by
    change t2.pc+(-1128) = 0x14001ccf0#64 + p.slide
    rw [pc2,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change 0x14001d130#64+l.slide+40+(-1128) = 0x14001ccf0#64+l.slide
    bv_omega
  have back : (p.child .wait .arm).ret = plus p.entry 44 := childRet e.linked bind

  have ret : reg t3 30 = (p.child .wait .arm).ret := by
    change t2.pc+4 = _
    rw [pc2,back];simp [plus,BitVec.add_assoc]
  have param : reg t3 0 = plus (p.frame .wait .windowsArm) 96 := by
    change u.sp+96 = p.frame .wait .windowsArm+96
    rw [h.sp] <;> rfl
  refine ⟨t3,?_,loadCounter e bind h.broad ?_ h.live target ret param,
    ⟨h.broad,h.stored,?_,?_,?_,h.vec,h.tp⟩⟩
  rotate_left
  · change u.sp = p.frame .wait .windowsArm - 0
    simpa using h.sp
  · simpa [t3,t2,op97fffee6,op910183e0,reg,RegFile.write,RegFile.read] using h.arg
  · simpa [t3,t2,op97fffee6,op910183e0,reg,RegFile.write,RegFile.read] using h.deadline
  · simpa [t3,t2,op97fffee6,op910183e0,reg,RegFile.write,RegFile.read] using h.x18
  have trail : Segment (engine .windows p) p.ret u
      ((Wait.beginPlan p .windowsArm).drop 9) t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨9,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ u]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.bl (-1128)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op97fffee6_eq _ t2]
    exact .nil _
  exact init.append trail

end Quic.ShellTime.ARM64.WaitProof
