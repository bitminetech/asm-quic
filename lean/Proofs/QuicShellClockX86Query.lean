import Proofs.QuicShellClockX86Entropy

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model destination Ready Reply)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def timeDst (p : Key) : Region := ⟨(Clock.scratch .linuxX86 p),16⟩

theorem timeRoom (g : Geometry .clock .linuxX86 p) :
    inside (p.stack .clock .linuxX86) (Clock.scratch .linuxX86 p) 16 ∧
    (timeDst p).Valid ∧ ∀ x, (timeDst p).Contains x → transient .linux p x := by
  have inStack := g.room 0 16 (by decide) (by decide)
  have valid := g.stackValid
  have low := g.low
  have top := g.frame_nat
  let frame := p.frame .clock .linuxX86
  have frameOk : (Region.mk frame 72).Valid := by
    change frame.toNat + 72 ≤ 2^64
    change frame.toNat = p.sp.toNat - 72 at top
    change 72 + _ + _ ≤ p.sp.toNat at low
    omega
  have eq : (Clock.scratch .linuxX86 p).toNat = frame.toNat + 0 :=
    offset_nat frameOk (d := 0) (w := 16) (by change 0+16 ≤ 72;decide) (by decide)
  change frame.toNat + 72 ≤ 2^64 at frameOk
  refine ⟨inStack,?_,?_⟩
  · change (Clock.scratch .linuxX86 p).toNat + 16 ≤ 2^64;omega
  · intro x mem
    change (Clock.scratch .linuxX86 p).toNat ≤ x.toNat ∧ x.toNat < (Clock.scratch .linuxX86 p).toNat+16 at mem
    refine .inl ⟨⟨Nat.le_trans inStack.1 mem.1,Nat.lt_of_lt_of_le mem.2 inStack.2⟩,?_⟩
    change x.toNat < frame.toNat + 24
    omega

theorem monoQuery {l : Load .linuxX86} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.rip = plus p.entry 17) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 17 5 .none,cpu .clock .linuxX86 p 22 4 .none,cpu .clock .linuxX86 p 26 5 .none] t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 31 ∧
      Calling .linux p s t .kernel .monotonic ∧
      destination .linux t .kernel = timeDst p ∧ t.mem = u.mem := by
  have g := e.geometry
  obtain ⟨room,valid,transient⟩ := timeRoom g
  have pc0 : u.rip = plus p.entry 17 := atPC
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ = ⟨plus p.entry 17,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opbf01000000 u
  have next0 : t1.rip = plus p.entry 22 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 22 := next0
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 22,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op488d3424 t1
  have next1 : t2.rip = plus p.entry 26 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.rip = plus p.entry 26 := next1
  have ev2 : observe t2 ⟨.mov .d (.reg .rax) (.imm 228), 5⟩ = ⟨plus p.entry 26,5,[]⟩ := by simp only [observe,pc2]
  let t3 := opb8e4000000 t2
  have next2 : t3.rip = plus p.entry 31 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 17 5 .none,cpu .clock .linuxX86 p 22 4 .none,cpu .clock .linuxX86 p 26 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf01000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 22 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 26 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 228), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb8e4000000_eq t2 h.live]
    exact .nil _
  have active : Active .linux p s t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,fun ne => False.elim (ne rfl)⟩
  have pointer : t3.regs.rsi = (Clock.scratch .linuxX86 p) := by
    change u.regs.rsp = _
    rw [h.sp]
    simp [Clock.scratch,profile,plus]
  have dst : destination .linux t3 .kernel = timeDst p := by
    change Region.mk t3.regs.rsi 16 = _
    rw [pointer];rfl
  have ready : Ready .linux p t3 .kernel .monotonic := by
    refine ⟨h.live,h.df,alignedFrame g,(show _ ∧ _ from ⟨?_,h.sp⟩),(fun he => False.elim (by cases he)),
      ?_,?_,rfl,rfl,rfl,pointer⟩
    · change t3.rip+2 = plus p.entry 33
      rw [next2];simp [plus,BitVec.add_assoc]
    · rw [dst];exact valid
    · rw [dst]
      intro v hv
      exact e.canonicalData v (.inl ⟨Nat.le_trans room.1 hv.1,Nat.lt_of_lt_of_le hv.2 room.2⟩)
  exact ⟨t3,run,active,next2,⟨by decide,ready,h.broad,h.stored,h.arg,
    h.fs,h.gs,h.csr⟩,dst,rfl⟩

theorem wallQuery {l : Load .linuxX86} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.rip = plus p.entry 71) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 71 5 .none,cpu .clock .linuxX86 p 76 4 .none,cpu .clock .linuxX86 p 80 5 .none] t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 85 ∧
      Calling .linux p s t .kernel .wall ∧
      destination .linux t .kernel = timeDst p ∧ t.mem = u.mem := by
  have g := e.geometry
  obtain ⟨room,valid,transient⟩ := timeRoom g
  have pc0 : u.rip = plus p.entry 71 := atPC
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩ = ⟨plus p.entry 71,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opbf00000000 u
  have next0 : t1.rip = plus p.entry 76 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 76 := next0
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 76,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op488d3424 t1
  have next1 : t2.rip = plus p.entry 80 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.rip = plus p.entry 80 := next1
  have ev2 : observe t2 ⟨.mov .d (.reg .rax) (.imm 228), 5⟩ = ⟨plus p.entry 80,5,[]⟩ := by simp only [observe,pc2]
  let t3 := opb8e4000000 t2
  have next2 : t3.rip = plus p.entry 85 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 71 5 .none,cpu .clock .linuxX86 p 76 4 .none,cpu .clock .linuxX86 p 80 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 71 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf00000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 76 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 80 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 228), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb8e4000000_eq t2 h.live]
    exact .nil _
  have active : Active .linux p s t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,fun ne => False.elim (ne rfl)⟩
  have pointer : t3.regs.rsi = (Clock.scratch .linuxX86 p) := by
    change u.regs.rsp = _
    rw [h.sp]
    simp [Clock.scratch,profile,plus]
  have dst : destination .linux t3 .kernel = timeDst p := by
    change Region.mk t3.regs.rsi 16 = _
    rw [pointer];rfl
  have ready : Ready .linux p t3 .kernel .wall := by
    refine ⟨h.live,h.df,alignedFrame g,(show _ ∧ _ from ⟨?_,h.sp⟩),(fun he => False.elim (by cases he)),
      ?_,?_,rfl,rfl,rfl,pointer⟩
    · change t3.rip+2 = plus p.entry 87
      rw [next2];simp [plus,BitVec.add_assoc]
    · rw [dst];exact valid
    · rw [dst]
      intro v hv
      exact e.canonicalData v (.inl ⟨Nat.le_trans room.1 hv.1,Nat.lt_of_lt_of_le hv.2 room.2⟩)
  exact ⟨t3,run,active,next2,⟨by decide,ready,h.broad,h.stored,h.arg,
    h.fs,h.gs,h.csr⟩,dst,rfl⟩

end Quic.ShellTime.X86_64
