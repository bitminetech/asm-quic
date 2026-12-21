import Proofs.QuicOnAckRISCV64Finish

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

def gateLog (b : Buffers) : List Event :=
  [⟨address b.entry 48,fetchWidth (address b.entry 48) 48,[]⟩,
   ⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[]⟩]

theorem gateScope (e : Loaded l a) : Scoped .linuxRV a.b (gateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 48)
    (by change 48 + _ ≤ 752;have := (fw 48).2;omega) (fw 48).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 752;have := (fw 50).2;omega) (fw 50).1 noAccess) ?_
  exact .empty

theorem gate (e : Loaded l a) {q : Request} (act : Active l a q s 48)
    (bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a s) (saved a.initial)) :
    ∃ t, Path engine .linuxRV a.b (gateLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
        (saved a.initial) ∧
      HasWord t 23 0 ∧ Active l a q t (if q.count = 0 then 720 else 54) := by
  obtain ⟨mv,p⟩ := one_addi e act.atSite (src := 0) (dst := 23) (by decide +kernel)
    (inst48 s (e.controls _ act.atSite.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep l.actualEntry 48 s 23 0
  change At (a := a) l u 50 at p
  have r0 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 48,fetchWidth (address l.actualEntry 48) 48,[]⟩] s u at r0
  rw [← e.located.entry] at r0
  have batch : HasWord u 23 0 := word_set (validReg _ (by decide)) _
  have br := one_branch e p (lhs := 20) (rhs := 0) (target := 720) (by decide +kernel)
    (inst50 u (e.controls _ p.frame).2.2) .eq 670 q.count 0
    (.inr (validReg _ (by decide))) (.inl rfl) (act.count.regKeep (by decide)) rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : q.count = 0
  · simp only [if_pos take] at br ⊢
    let t := jumpStep l.actualEntry 50 u (address l.actualEntry 720)
    obtain ⟨run,pc⟩ := br
    have r1 := run.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
      fetchWidth (address l.actualEntry 50) 50,[]⟩] u t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,bank,jump_keeps batch (by decide) (by decide),pc,?_,?_,?_,?_,?_,?_,?_⟩
    · exact jump_keeps (act.sp.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (act.arena.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (act.ranges.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (act.space.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (act.count.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (act.delay.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (act.connection.regKeep (by decide)) (by decide) (by decide)
  · simp only [if_neg take] at br ⊢
    let t := skipStep l.actualEntry 50 u
    obtain ⟨run,pc⟩ := br
    have r1 := run.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
      fetchWidth (address l.actualEntry 50) 50,[]⟩] u t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,bank,skip_keeps batch (by decide) (by decide),pc,?_,?_,?_,?_,?_,?_,?_⟩
    · exact skip_keeps (act.sp.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (act.arena.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (act.ranges.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (act.space.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (act.count.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (act.delay.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (act.connection.regKeep (by decide)) (by decide) (by decide)

end Quic.OnAck.RISCV64
