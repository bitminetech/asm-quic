import Proofs.QuicShellWaitARM64Reply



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

def timeDst (p : Key) : Region := ⟨(Wait.scratch .linuxArm p),16⟩

theorem timeRoom (g : Geometry .wait .linuxArm p) :
    inside (p.stack .wait .linuxArm) (Wait.scratch .linuxArm p) 16 ∧
    (timeDst p).Valid ∧ ∀ x, (timeDst p).Contains x → transient .linux p x := by
  have inStack := g.room 144 16 (by decide) (by decide)
  have valid := g.stackValid
  have low := g.low
  have top := g.frame_nat
  let frame := p.frame .wait .linuxArm
  have frameOk : (Region.mk frame 160).Valid := by
    change frame.toNat + 160 ≤ 2^64
    change frame.toNat = p.sp.toNat - 160 at top
    change 160 + _ + _ ≤ p.sp.toNat at low
    omega
  have eq : (Wait.scratch .linuxArm p).toNat = frame.toNat + 144 :=
    offset_nat frameOk (d := 144) (w := 16) (by change 144+16 ≤ 160;decide) (by decide)
  change frame.toNat + 160 ≤ 2^64 at frameOk
  refine ⟨inStack,?_,?_⟩
  · change (Wait.scratch .linuxArm p).toNat + 16 ≤ 2^64;omega
  · intro x mem
    change (Wait.scratch .linuxArm p).toNat ≤ x.toNat ∧ x.toNat < (Wait.scratch .linuxArm p).toNat+16 at mem
    refine ⟨⟨Nat.le_trans inStack.1 mem.1,Nat.lt_of_lt_of_le mem.2 inStack.2⟩,?_⟩
    right;change frame.toNat + 96 ≤ x.toNat
    omega

theorem syscall48 {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Stable .linux p s t) (pc : t.pc = plus p.entry 48) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 48,4,[]⟩) .kernel) := by
  obtain ⟨hit,fetch⟩ := fetched (t := t) e h.broad e.program (fun _ => Or.inl)
    e.geometry.code ⟨12,by decide⟩ (.system false 0) (by rfl) pc
  obtain ⟨first,second,child,back⟩ := Loaded.gates e hit
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  change advance .wait (profile .linux) p t = _
  simp only [advance,h.live,first,second,child,Bool.false_eq_true,if_false,fetch,
    Option.bind_eq_bind,Option.bind_some]
  change some (Move.native (some ⟨t.pc,4,[]⟩) .kernel) = _
  rw [pc]

theorem syscall204 {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Stable .linux p s t) (pc : t.pc = plus p.entry 204) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 204,4,[]⟩) .kernel) := by
  obtain ⟨hit,fetch⟩ := fetched (t := t) e h.broad e.program (fun _ => Or.inl)
    e.geometry.code ⟨51,by decide⟩ (.system false 0) (by rfl) pc
  obtain ⟨first,second,child,back⟩ := Loaded.gates e hit
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  change advance .wait (profile .linux) p t = _
  simp only [advance,h.live,first,second,child,Bool.false_eq_true,if_false,fetch,
    Option.bind_eq_bind,Option.bind_some]
  change some (Move.native (some ⟨t.pc,4,[]⟩) .kernel) = _
  rw [pc]


theorem monoQuery {l : Load .linuxArm} (e : Loaded .wait .linux l p s) (h : Armed .linux p s w u)
    (atPC : u.pc = plus p.entry 36) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 36 4 .none,cpu .wait .linuxArm p 40 4 .none,cpu .wait .linuxArm p 44 4 .none] t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 48 ∧
      Calling .linux p w s t .kernel .monotonic ∧
      array .linux t .kernel = timeDst p ∧ interval .linux t = ⟨0,0⟩ ∧
      (args t).a1 = (Wait.scratch .linuxArm p) := by
  have g := e.geometry
  obtain ⟨room,valid,transient⟩ := timeRoom g
  have pc0 : u.pc = plus p.entry 36 := atPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 1 0) = ⟨plus p.entry 36,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800020 u
  have next0 : t1.pc = plus p.entry 40 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 40 := next0
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 144 false) = ⟨plus p.entry 40,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op910243e1 t1
  have next1 : t2.pc = plus p.entry 44 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.pc = plus p.entry 44 := next1
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 8) 113 0) = ⟨plus p.entry 44,4,[]⟩ := by simp only [observe,pc2]
  let t3 := opd2800e28 t2
  have next2 : t3.pc = plus p.entry 48 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 36 4 .none,cpu .wait .linuxArm p 40 4 .none,cpu .wait .linuxArm p 44 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨9,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 1 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800020_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨10,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 144 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910243e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨11,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 113 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800e28_eq _ t2]
    exact .nil _
  have active : Armed .linux p s w t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩
  have pointer : (args t3).a1 = (Wait.scratch .linuxArm p) := by
    change u.sp + 144 = _
    rw [h.sp];rfl
  have dst : array .linux t3 .kernel = timeDst p := by
    change Region.mk (args t3).a1 16 = _
    rw [pointer];rfl
  have zero : interval .linux t3 = ⟨0,0⟩ := rfl
  have ready : Ready .linux p t3 .kernel .monotonic := by
    refine ⟨h.live,h.sp,alignedFrame g,?_,?_,rfl,rfl,rfl,pointer⟩
    · change t3.pc+4 = plus p.entry 52
      rw [next2];simp [plus,BitVec.add_assoc]
    · intro v hv sz
      rw [dst,zero] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨valid,(MemoryFrame.writeable active.broad _ _).trans (e.stackWrite _ _ room),
          active.broad.readable _ _ (e.stackRead _ _ room)⟩
      · contradiction
  exact ⟨t3,run,active,next2,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,
    h.x18,h.vec,h.tp⟩,dst,zero,pointer⟩

end Quic.ShellTime.ARM64.WaitProof
