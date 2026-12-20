import Proofs.QuicFramesOutRISCV64BranchSites
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

def phaseLog (b : Buffers) : List Event :=
  [⟨address b.entry 60,fetchWidth (address b.entry 60) 60,[(.read,b.connection+8,8)]⟩,
   ⟨address b.entry 64,fetchWidth (address b.entry 64) 64,[]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[]⟩]

theorem phaseScope (e : Loaded l a) : Scoped .linuxRV a.b (phaseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 60)
    (by change 60 + _ ≤ 1012;have := (fw 60).2;omega) (fw 60).1 (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads .linuxRV a.b (a.b.connection+8) 8 from
        .inl (g.connectionRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by change 64 + _ ≤ 1012;have := (fw 64).2;omega) (fw 64).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by change 66 + _ ≤ 1012;have := (fw 66).2;omega) (fw 66).1 noAccess) ?_
  exact .empty

theorem phaseBranch (e : Loaded l a) (h : Active l a s 60 n)
    (bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (phaseLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.phase = 3 then 206 else 70) n := by
  have g := e.geometry
  have hit := g.connectionRead (i := 8) (by decide)
  have valid : (a.b.connection+8).toNat+8 ≤ 2^64 := subvalid g.state hit
  have access : canRead a.b (a.b.connection+8) 8 :=
    ⟨by decide,g.connAligned (i := 8) (by decide) (by decide),.inl hit⟩
  have loc : reg s .x9 = a.b.connection := by
    have ptr := h.connection
    change s.regs.get? .x9 = some a.b.connection at ptr
    simp [reg,ptr]
  have data : mappedBytes (mapping a s) (a.b.connection+8) 8 = a.b.phase.toBitVec :=
    (mappedWord valid rfl).trans (bank.phase g e.fields (fun _ ok => mappedWord ok rfl))
  obtain ⟨read,p1⟩ := one_load8 e h.atSite (src := 9) (dst := 5) (by decide +kernel)
    (inst60 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.connection 8 rfl (a.b.connection+8) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read p1
  let u := regStep l.actualEntry 60 s 5 (a.b.phase.toBitVec)
  change At (a := a) l u 64 at p1
  have hu : Active l a u 64 n := h.regNext p1 (by decide)
  have value : HasWord u 5 (a.b.phase.toBitVec) := word_set (validReg _ (by decide)) _
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 60,fetchWidth (address l.actualEntry 60) 60,
    [(.read,reg s .x9+8,8)]⟩] s u at first
  rw [loc] at first
  obtain ⟨lit,p2⟩ := one_addi e p1 (src := 0) (dst := 6) (by decide +kernel)
    (inst64 u (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 3 rfl
  let v := regStep l.actualEntry 64 u 6 3
  change At (a := a) l v 66 at p2
  have hv : Active l a v 66 n := hu.regNext p2 (by decide)
  have testVal : HasWord v 6 3 := word_set (validReg _ (by decide)) _
  have prior : HasWord v 5 a.b.phase.toBitVec := value.regKeep (by decide)
  have branch := one_branch e p2 (lhs := 5) (rhs := 6) (target := 206) (by decide +kernel)
    (inst66 v (e.controls _ p2.frame).2.2) .eq 140 _ 3 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) prior testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (a.b.phase.toBitVec) 3 =
      decide (a.b.phase = 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq]
    exact phase_eq _
  simp only [test] at branch
  rw [phaseLog,e.located.entry]
  by_cases take : a.b.phase = 3
  · simp [take] at branch ⊢
    exact ⟨_,first.append (lit.path.append branch.1.path),rfl,hv.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,first.append (lit.path.append branch.1.path),rfl,hv.skipNext branch.2⟩

def rangesLog (b : Buffers) : List Event :=
  [⟨address b.entry 70,fetchWidth (address b.entry 70) 70,[(.read,b.sprec+72,8)]⟩,
   ⟨address b.entry 74,fetchWidth (address b.entry 74) 74,[]⟩]

theorem rangesScope (e : Loaded l a) : Scoped .linuxRV a.b (rangesLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 70)
    (by change 70 + _ ≤ 1012;have := (fw 70).2;omega) (fw 70).1 (singleAccess
      (x := (.read,a.b.sprec+72,8)) (show reads .linuxRV a.b (a.b.sprec+72) 8 from
        .inl (g.spaceRead (i := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 74)
    (by change 74 + _ ≤ 1012;have := (fw 74).2;omega) (fw 74).1 noAccess) ?_
  exact .empty

theorem rangesBranch (e : Loaded l a) (h : Active l a s 70 n)
    (bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (rangesLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.ranges.length = 0 then 474 else 78) n := by
  have g := e.geometry
  have hit := g.spaceRead (i := 72) (by decide)
  have valid : (a.b.sprec+72).toNat+8 ≤ 2^64 := subvalid g.state hit
  have access : canRead a.b (a.b.sprec+72) 8 :=
    ⟨by decide,g.spaceAligned (i := 72) (by decide) (by decide),.inl hit⟩
  have loc : reg s .x24 = a.b.sprec := by
    have ptr := h.sprec
    change s.regs.get? .x24 = some a.b.sprec at ptr
    simp [reg,ptr]
  have data : mappedBytes (mapping a s) (a.b.sprec+72) 8 = wordAt (bytes a s) (a.b.sprec+72) :=
    mappedWord valid rfl
  obtain ⟨read,p1⟩ := one_load8 e h.atSite (src := 24) (dst := 5) (by decide +kernel)
    (inst70 s (e.controls _ h.atSite.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sprec 72 rfl (a.b.sprec+72) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read p1
  let u := regStep l.actualEntry 70 s 5 (wordAt (bytes a s) (a.b.sprec+72))
  change At (a := a) l u 74 at p1
  have hu : Active l a u 74 n := h.regNext p1 (by decide)
  have value : HasWord u 5 (wordAt (bytes a s) (a.b.sprec+72)) := word_set (validReg _ (by decide)) _
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 70,fetchWidth (address l.actualEntry 70) 70,
    [(.read,reg s .x24+72,8)]⟩] s u at first
  rw [loc] at first
  have branch := one_branch e p1 (lhs := 5) (rhs := 0) (target := 474) (by decide +kernel)
    (inst74 u (e.controls _ p1.frame).2.2) .eq 400 _ 0 (.inr (validReg _ (by decide)))
    (.inl rfl) value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (wordAt (bytes a s) (a.b.sprec+72)) 0 =
      decide (a.b.ranges.length = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq]
    rw [← BitVec.toNat_inj,bank.ranges g e.fields (fun _ ok => mappedWord ok rfl)];rfl
  simp only [test] at branch
  rw [rangesLog,e.located.entry]
  by_cases take : a.b.ranges.length = 0
  · simp [take] at branch ⊢
    exact ⟨_,first.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,first.append branch.1.path,rfl,hu.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
