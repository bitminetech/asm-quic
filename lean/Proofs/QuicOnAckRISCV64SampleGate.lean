import Proofs.QuicOnAckRISCV64Unwind

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def sampleGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 460,fetchWidth (address b.entry 460) 460,[]⟩,
   ⟨address b.entry 464,fetchWidth (address b.entry 464) 464,[]⟩,
   ⟨address b.entry 466,fetchWidth (address b.entry 466) 466,[]⟩]

theorem sampleGateScope (e : Loaded l a) : Scoped .linuxRV a.b (sampleGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 460)
    (by change 460 + _ ≤ 752;have := (fw 460).2;omega) (fw 460).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by change 464 + _ ≤ 752;have := (fw 464).2;omega) (fw 464).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 466)
    (by change 466 + _ ≤ 752;have := (fw 466).2;omega) (fw 466).1 noAccess) ?_
  exact .empty


theorem sampleGate (e : Loaded l a) (h : Sweep l a q k m u z s 460) :
    ∃ t, Path engine .linuxRV a.b (sampleGateLog a.b) s t ∧
      Sweep l a q k m u z t (if z.flags &&& 6 ≠ 6 then 518 else 470) := by
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_andi e (off := 460) p0 (src := 23) (dst := 5) (by decide +kernel)
    (inst460 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.batch 6 rfl
  let u1 := regStep l.actualEntry 460 u0 5 (z.flags &&& 6)
  change At (a := a) l u1 464 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 460,
    fetchWidth (address l.actualEntry 460) 460,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (z.flags &&& 6) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 464) p1 (src := 0) (dst := 6) (by decide +kernel)
    (inst464 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 6 rfl
  let u2 := regStep l.actualEntry 464 u1 6 (6)
  change At (a := a) l u2 466 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 464,
    fetchWidth (address l.actualEntry 464) 464,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (6) := word_set (validReg _ (by decide)) _
  have low : HasWord u2 5 (z.flags &&& 6) := by apply HasWord.regKeep _ (by decide);exact h1
  have br := one_branch e p2 (lhs := 5) (rhs := 6) (target := 518) (by decide +kernel)
    (inst466 u2 (e.controls _ p2.frame).2.2)
    .ne (52) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    low h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : z.flags &&& 6 ≠ 6
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 466 u2 (address l.actualEntry 518)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 466,
      fetchWidth (address l.actualEntry 466) 466,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.selected
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 466 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 466,
      fetchWidth (address l.actualEntry 466) 466,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.selected

end Quic.OnAck.RISCV64
