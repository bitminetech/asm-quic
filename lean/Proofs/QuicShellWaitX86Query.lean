import Proofs.QuicShellWaitX86Reply



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

def timeDst (p : Key) : Region := ⟨(Wait.scratch .linuxX86 p),16⟩

theorem timeRoom (g : Geometry .wait .linuxX86 p) :
    inside (p.stack .wait .linuxX86) (Wait.scratch .linuxX86 p) 16 ∧
    (timeDst p).Valid ∧ ∀ x, (timeDst p).Contains x → transient .linux p x := by
  have inStack := g.room 48 16 (by decide) (by decide)
  have valid := g.stackValid
  have low := g.low
  have top := g.frame_nat
  let frame := p.frame .wait .linuxX86
  have frameOk : (Region.mk frame 120).Valid := by
    change frame.toNat + 120 ≤ 2^64
    change frame.toNat = p.sp.toNat - 120 at top
    change 120 + _ + _ ≤ p.sp.toNat at low
    omega
  have eq : (Wait.scratch .linuxX86 p).toNat = frame.toNat + 48 :=
    offset_nat frameOk (d := 48) (w := 16) (by change 48+16 ≤ 120;decide) (by decide)
  change frame.toNat + 120 ≤ 2^64 at frameOk
  refine ⟨inStack,?_,?_⟩
  · change (Wait.scratch .linuxX86 p).toNat + 16 ≤ 2^64;omega
  · intro x mem
    change (Wait.scratch .linuxX86 p).toNat ≤ x.toNat ∧ x.toNat < (Wait.scratch .linuxX86 p).toNat+16 at mem
    refine ⟨⟨Nat.le_trans inStack.1 mem.1,Nat.lt_of_lt_of_le mem.2 inStack.2⟩,?_⟩
    change x.toNat < frame.toNat + 72
    omega

theorem syscall35 {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Stable .linux p s t) (pc : t.rip = plus p.entry 35) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 35,2,[]⟩) .kernel) := by
  obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 35 2 (by decide) (by decide)
    .syscall (by rfl) pc h.live
  obtain ⟨first,second,child,back⟩ := Loaded.gates e (.inl hit)
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  have d : (t.rip-p.entry).toNat = 35 := by
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel];rfl
  have no : ((image .wait .linuxX86).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := rfl
  have w : width .wait .linuxX86 35 = 2 := by decide
  change advance .wait .linuxX86 p t = _
  simp only [advance,h.live,Option.isNone_none,first,second,child,no,Bool.false_eq_true,if_false,d,w,read]
  rw [pc];rfl

theorem syscall189 {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Stable .linux p s t) (pc : t.rip = plus p.entry 189) :
    (engine .linux p).pc t ≠ some p.ret ∧
    (engine .linux p).step t = some (.native (some ⟨plus p.entry 189,2,[]⟩) .kernel) := by
  obtain ⟨hit,read⟩ := bodyFetch (t := t) e h.broad 189 2 (by decide) (by decide)
    .syscall (by rfl) pc h.live
  obtain ⟨first,second,child,back⟩ := Loaded.gates e (.inl hit)
  refine ⟨fun eq => back (Option.some.inj eq),?_⟩
  have d : (t.rip-p.entry).toNat = 189 := by
    rw [pc,plus,BitVec.add_comm,BitVec.add_sub_cancel];rfl
  have no : ((image .wait .linuxX86).imports.any (fun b => b.thunk+p.slide == t.rip)) = false := rfl
  have w : width .wait .linuxX86 189 = 2 := by decide
  change advance .wait .linuxX86 p t = _
  simp only [advance,h.live,Option.isNone_none,first,second,child,no,Bool.false_eq_true,if_false,d,w,read]
  rw [pc];rfl


theorem monoQuery {l : Load .linuxX86} (e : Loaded .wait .linux l p s) (h : Armed .linux p s w u)
    (atPC : u.rip = plus p.entry 20) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 20 5 .none,cpu .wait .linuxX86 p 25 5 .none,cpu .wait .linuxX86 p 30 5 .none] t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 35 ∧
      Calling .linux p w s t .kernel .monotonic ∧
      array .linux t .kernel = timeDst p ∧ interval .linux t = ⟨0,0⟩ ∧
      (args .linux t).a1 = (Wait.scratch .linuxX86 p) := by
  have g := e.geometry
  obtain ⟨room,valid,transient⟩ := timeRoom g
  have pc0 : u.rip = plus p.entry 20 := atPC
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ = ⟨plus p.entry 20,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opbf01000000 u
  have next0 : t1.rip = plus p.entry 25 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 25 := next0
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 25,5,[]⟩ := by simp only [observe,pc1]
  let t2 := op488d742430 t1
  have next1 : t2.rip = plus p.entry 30 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.rip = plus p.entry 30 := next1
  have ev2 : observe t2 ⟨.mov .d (.reg .rax) (.imm 228), 5⟩ = ⟨plus p.entry 30,5,[]⟩ := by simp only [observe,pc2]
  let t3 := opb8e4000000 t2
  have next2 : t3.rip = plus p.entry 35 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 20 5 .none,cpu .wait .linuxX86 p 25 5 .none,cpu .wait .linuxX86 p 30 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 20 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf01000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 25 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d742430_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 30 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 228), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb8e4000000_eq t2 h.live]
    exact .nil _
  have active : Armed .linux p s w t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩
  have pointer : (args .linux t3).a1 = (Wait.scratch .linuxX86 p) := by
    change u.regs.rsp + 48 = _
    rw [h.sp];rfl
  have dst : array .linux t3 .kernel = timeDst p := by
    change Region.mk (args .linux t3).a1 16 = _
    rw [pointer];rfl
  have zero : interval .linux t3 = ⟨0,0⟩ := rfl
  have ready : Ready .linux p t3 .kernel .monotonic := by
    refine ⟨h.live,h.df,alignedFrame g,(show _ ∧ _ from ⟨?_,h.sp⟩),(fun he => False.elim (by cases he)),
      ?_,rfl,rfl,rfl,pointer⟩
    · change t3.rip+2 = plus p.entry 37
      rw [next2];simp [plus,BitVec.add_assoc]
    · intro v hv
      rw [dst,zero] at hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · refine ⟨valid,?_⟩
        intro x hx
        exact e.canonicalData x (.inl ⟨Nat.le_trans room.1 hx.1,Nat.lt_of_lt_of_le hx.2 room.2⟩)
      · exact ⟨by change 0+0 ≤ 2^64; decide,fun x h => False.elim (Nat.not_lt_zero _ h.2)⟩
  exact ⟨t3,run,active,next2,⟨by decide,ready,h.broad,h.stored,h.arg,h.deadline,
    h.fs,h.gs,h.csr⟩,dst,zero,pointer⟩

end Quic.ShellTime.X86_64.WaitProof
