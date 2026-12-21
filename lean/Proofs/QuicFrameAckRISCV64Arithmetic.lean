import Proofs.QuicFrameAckScaleValue
import Proofs.QuicFrameAckRISCV64ShiftOps
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64DelaySites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def arithmeticLog (b : Buffers) (raw ex : Address) : List Event :=
  [⟨address b.entry 136,fetchWidth (address b.entry 136) 136,[]⟩,
   ⟨address b.entry 140,fetchWidth (address b.entry 140) 140,[]⟩,
   ⟨address b.entry 144,fetchWidth (address b.entry 144) 144,[]⟩] ++
    if raw <<< ex.toNat >>> ex.toNat = raw then [] else
      [⟨address b.entry 148,fetchWidth (address b.entry 148) 148,[]⟩]

theorem arithmeticScope (e : Loaded l a) (raw ex : Address) : Scoped .linuxRV a.b (arithmeticLog a.b raw ex) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 136)
    (by change 136 + _ ≤ 536;have := (fw 136).2;omega) (fw 136).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by change 140 + _ ≤ 536;have := (fw 140).2;omega) (fw 140).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by change 144 + _ ≤ 536;have := (fw 144).2;omega) (fw 144).1 noAccess) ?_
  dsimp only [List.nil_append]
  split
  · exact .empty
  refine Scoped.cons (g.observed (d := 148)
    (by change 148 + _ ≤ 536;have := (fw 148).2;omega) (fw 148).1 noAccess) ?_
  exact .empty


theorem arithmetic (e : Loaded l a) {u0 : RAMMachine} {q : Input}
    {raw ex cursor stop count : Address}
    (act : Active l a q u0 136) (cap : ex.toNat ≤ 20)
    (value : HasWord u0 5 raw) (shift : HasWord u0 6 ex)
    (cur : HasWord u0 18 cursor) (last : HasWord u0 19 stop) (num : HasWord u0 22 count) :
    ∃ t, Path engine .linuxRV a.b (arithmeticLog a.b raw ex) u0 t ∧ Active l a q t 150 ∧
      bytes a t = bytes a u0 ∧ HasWord t 18 cursor ∧ HasWord t 19 stop ∧ HasWord t 22 count ∧
      HasWord t 7 (scaled raw ex) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sll e p0 (lhs := 5) (rhs := 6) (dst := 7) (by decide +kernel)
    (inst136 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ value shift rfl
  rw [shiftAmount ex cap] at mv0 p1
  let u1 := regStep l.actualEntry 136 u0 7 (raw <<< ex.toNat)
  change At (a := a) l u1 140 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 136,
    fetchWidth (address l.actualEntry 136) 136,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have left : HasWord u1 7 (raw <<< ex.toNat) := word_set (validReg _ (by decide)) _
  have amt : HasWord u1 6 ex := shift.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_srl e p1 (lhs := 7) (rhs := 6) (dst := 28) (by decide +kernel)
    (inst140 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ left amt rfl
  rw [shiftAmount ex cap] at mv1 p2
  let u2 := regStep l.actualEntry 140 u1 28 (raw <<< ex.toNat >>> ex.toNat)
  change At (a := a) l u2 144 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 140,
    fetchWidth (address l.actualEntry 140) 140,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have back : HasWord u2 28 (raw <<< ex.toNat >>> ex.toNat) := word_set (validReg _ (by decide)) _
  have orig : HasWord u2 5 raw := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact value
  have br := one_branch e p2 (lhs := 5) (rhs := 28) (target := 150) (by decide +kernel)
    (inst144 u2 (e.controls _ p2.frame).2.2) .eq 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    orig back rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  rw [← scaleValue raw ex cap]
  unfold arithmeticLog
  by_cases take : raw <<< ex.toNat >>> ex.toNat = raw
  · rw [if_pos take.symm,if_pos take.symm] at br
    rw [if_pos take,if_pos take]
    obtain ⟨mv2,p3⟩ := br
    let u3 := jumpStep l.actualEntry 144 u2 (address l.actualEntry 150)
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 144,
      fetchWidth (address l.actualEntry 144) 144,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    have final : HasWord u3 7 (raw <<< ex.toNat) := by
      apply jump_keeps _ (by decide) (by decide)
      exact left.regKeep (by decide)
    refine ⟨u3,r0.append (r1.append r2),⟨p3,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,final⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact cur
    · exact last
    · exact num
  · rw [if_neg (Ne.symm take),if_neg (Ne.symm take)] at br
    rw [if_neg take,if_neg take]
    obtain ⟨mv2,p3⟩ := br
    let u3 := skipStep l.actualEntry 144 u2
    have r2 := mv2.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 144,
      fetchWidth (address l.actualEntry 144) 144,[]⟩] u2 u3 at r2
    rw [← e.located.entry] at r2
    change At (a := a) l u3 148 at p3
    obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 0) (dst := 7) (by decide +kernel)
      (inst148 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
    let u4 := regStep l.actualEntry 148 u3 7 (-1)
    have r3 := mv3.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 148,
      fetchWidth (address l.actualEntry 148) 148,[]⟩] u3 u4 at r3
    rw [← e.located.entry] at r3
    have final : HasWord u4 7 (-1) := word_set (validReg _ (by decide)) _
    refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨p4,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,final⟩
    all_goals
      apply HasWord.regKeep _ (by decide)
      apply skip_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact cur
    · exact last
    · exact num

end Quic.FrameAck.RISCV64
