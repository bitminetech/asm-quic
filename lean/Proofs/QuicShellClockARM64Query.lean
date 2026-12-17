import Proofs.QuicShellClockARM64Entropy

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model destination Ready Reply)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def timeDst (p : Key) : Region := ⟨(Clock.scratch .linuxArm p),16⟩

theorem timeRoom (g : Geometry .clock .linuxArm p) :
    inside (p.stack .clock .linuxArm) (Clock.scratch .linuxArm p) 16 ∧
    (timeDst p).Valid ∧ ∀ x, (timeDst p).Contains x → transient .linux p x := by
  have inStack := g.room 96 16 (by decide) (by decide)
  have valid := g.stackValid
  have low := g.low
  have top := g.frame_nat
  let frame := p.frame .clock .linuxArm
  have frameOk : (Region.mk frame 112).Valid := by
    change frame.toNat + 112 ≤ 2^64
    change frame.toNat = p.sp.toNat - 112 at top
    change 112 + _ + _ ≤ p.sp.toNat at low
    omega
  have eq : (Clock.scratch .linuxArm p).toNat = frame.toNat + 96 :=
    offset_nat frameOk (d := 96) (w := 16) (by change 96+16 ≤ 112;decide) (by decide)
  change frame.toNat + 112 ≤ 2^64 at frameOk
  refine ⟨inStack,?_,?_⟩
  · change (Clock.scratch .linuxArm p).toNat + 16 ≤ 2^64;omega
  · intro x mem
    change (Clock.scratch .linuxArm p).toNat ≤ x.toNat ∧ x.toNat < (Clock.scratch .linuxArm p).toNat+16 at mem
    refine .inl ⟨⟨Nat.le_trans inStack.1 mem.1,Nat.lt_of_lt_of_le mem.2 inStack.2⟩,?_⟩
    right;change frame.toNat + 96 ≤ x.toNat
    omega

theorem monoQuery {l : Load .linuxArm} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.pc = plus p.entry 32) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 32 4 .none,cpu .clock .linuxArm p 36 4 .none,cpu .clock .linuxArm p 40 4 .none] t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 44 ∧
      Calling .linux p s t .kernel .monotonic ∧
      destination .linux t .kernel = timeDst p ∧ t.mem = u.mem := by
  have g := e.geometry
  obtain ⟨room,valid,transient⟩ := timeRoom g
  have pc0 : u.pc = plus p.entry 32 := atPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 1 0) = ⟨plus p.entry 32,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800020 u
  have next0 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 36 := next0
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 36,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op910183e1 t1
  have next1 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.pc = plus p.entry 40 := next1
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 8) 113 0) = ⟨plus p.entry 40,4,[]⟩ := by simp only [observe,pc2]
  let t3 := opd2800e28 t2
  have next2 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 32 4 .none,cpu .clock .linuxArm p 36 4 .none,cpu .clock .linuxArm p 40 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 1 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800020_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 113 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800e28_eq _ t2]
    exact .nil _
  have active : Active .linux p s t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,fun ne => False.elim (ne rfl)⟩
  have pointer : reg t3 1 = (Clock.scratch .linuxArm p) := by
    change u.sp + 96 = _
    rw [h.sp]
    rfl
  have dst : destination .linux t3 .kernel = timeDst p := by
    change Region.mk (reg t3 1) 16 = _
    rw [pointer];rfl
  have ready : Ready .linux p t3 .kernel .monotonic := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,?_,rfl,rfl,rfl,pointer⟩
    · change t3.pc+4 = plus p.entry 48
      rw [next2];simp [plus,BitVec.add_assoc]
    · intro _
      rw [dst]
      exact ⟨valid,(MemoryFrame.writeable active.broad _ _).trans (e.stackWrite _ _ room)⟩
  exact ⟨t3,run,active,next2,⟨by decide,ready,h.broad,h.stored,h.arg,
    fun ne => False.elim (ne rfl),h.x18,h.vec,h.tp⟩,dst,rfl⟩

theorem wallQuery {l : Load .linuxArm} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.pc = plus p.entry 88) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 88 4 .none,cpu .clock .linuxArm p 92 4 .none,cpu .clock .linuxArm p 96 4 .none] t ∧
      Active .linux p s t ∧ t.pc = plus p.entry 100 ∧
      Calling .linux p s t .kernel .wall ∧
      destination .linux t .kernel = timeDst p ∧ t.mem = u.mem := by
  have g := e.geometry
  obtain ⟨room,valid,transient⟩ := timeRoom g
  have pc0 : u.pc = plus p.entry 88 := atPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800000 u
  have next0 : t1.pc = plus p.entry 92 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 92 := next0
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op910183e1 t1
  have next1 : t2.pc = plus p.entry 96 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.pc = plus p.entry 96 := next1
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 8) 113 0) = ⟨plus p.entry 96,4,[]⟩ := by simp only [observe,pc2]
  let t3 := opd2800e28 t2
  have next2 : t3.pc = plus p.entry 100 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxArm p 88 4 .none,cpu .clock .linuxArm p 92 4 .none,cpu .clock .linuxArm p 96 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨22,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨23,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨24,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 113 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800e28_eq _ t2]
    exact .nil _
  have active : Active .linux p s t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,fun ne => False.elim (ne rfl)⟩
  have pointer : reg t3 1 = (Clock.scratch .linuxArm p) := by
    change u.sp + 96 = _
    rw [h.sp]
    rfl
  have dst : destination .linux t3 .kernel = timeDst p := by
    change Region.mk (reg t3 1) 16 = _
    rw [pointer];rfl
  have ready : Ready .linux p t3 .kernel .wall := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,?_,rfl,rfl,rfl,pointer⟩
    · change t3.pc+4 = plus p.entry 104
      rw [next2];simp [plus,BitVec.add_assoc]
    · intro _
      rw [dst]
      exact ⟨valid,(MemoryFrame.writeable active.broad _ _).trans (e.stackWrite _ _ room)⟩
  exact ⟨t3,run,active,next2,⟨by decide,ready,h.broad,h.stored,h.arg,
    fun ne => False.elim (ne rfl),h.x18,h.vec,h.tp⟩,dst,rfl⟩

end Quic.ShellTime.ARM64
