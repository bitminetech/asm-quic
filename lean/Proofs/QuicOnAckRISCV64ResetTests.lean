import Proofs.QuicOnAckRISCV64TimerSites
import Proofs.QuicOnAckRISCV64Sweep
import Proofs.QuicOnAckRISCV64Tests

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

variable {u : Bytes} {z : Evidence}
variable {origin : RAMMachine}

def resetRoleLog (b : Buffers) : List Event :=
  [⟨address b.entry 656,fetchWidth (address b.entry 656) 656,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 660,fetchWidth (address b.entry 660) 660,[]⟩]

theorem resetRoleScope (e : Loaded l a) : Scoped .linuxRV a.b (resetRoleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 656)
    (by change 656 + _ ≤ 752;have := (fw 656).2;omega) (fw 656).1 (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connHit (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 660)
    (by change 660 + _ ≤ 752;have := (fw 660).2;omega) (fw 660).1 noAccess) ?_
  exact .empty

theorem resetRole (e : Loaded l a) (h : Sweep (origin := origin) l a q k m u z s 656) :
    ∃ t, Path engine .linuxRV a.b (resetRoleLog a.b) s t ∧
      Sweep (origin := origin) l a q k m u z t (if wordAt u (a.b.connection+16) ≠ 0 then 702 else 664) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 656 := act.atSite
  have hit := g.connHit (d := 16) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  have src0 : HasWord u0 9 (a.b.connection) := act.connection
  have base0 : reg u0 .x9 = a.b.connection := by
    change u0.regs.get? .x9 = some (a.b.connection) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (a.b.connection+16) 8 := ⟨by decide,g.connAligned (d := 16) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (a.b.connection+16) 8 = wordAt u (a.b.connection+16) :=
    (mappedWord fit rfl).trans (h.bank.field g (d := 16) (by decide))
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst656 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 16 rfl (a.b.connection+16) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 656 u0 5 (wordAt u (a.b.connection+16))
  change At (origin := origin) (a := a) l u1 660 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 656,
    fetchWidth (address l.actualEntry 656) 656,[(.read,reg u0 .x9+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 5 (wordAt u (a.b.connection+16)) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 5) (rhs := 0) (target := 702) (by decide +kernel)
    (inst660 u1 (e.controls _ p1.frame).2.2)
    .ne 42 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h1 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : wordAt u (a.b.connection+16) ≠ 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 660 u1 (address l.actualEntry 702)
    change At (origin := origin) (a := a) l t 702 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 660,
      fetchWidth (address l.actualEntry 660) 660,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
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
    let t := skipStep l.actualEntry 660 u1
    change At (origin := origin) (a := a) l t 664 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 660,
      fetchWidth (address l.actualEntry 660) 660,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.selected

def resetConfirmedLog (b : Buffers) : List Event :=
  [⟨address b.entry 664,fetchWidth (address b.entry 664) 664,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 668,fetchWidth (address b.entry 668) 668,[]⟩,
   ⟨address b.entry 672,fetchWidth (address b.entry 672) 672,[]⟩]

theorem resetConfirmedScope (e : Loaded l a) : Scoped .linuxRV a.b (resetConfirmedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 664)
    (by change 664 + _ ≤ 752;have := (fw 664).2;omega) (fw 664).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 668)
    (by change 668 + _ ≤ 752;have := (fw 668).2;omega) (fw 668).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 672)
    (by change 672 + _ ≤ 752;have := (fw 672).2;omega) (fw 672).1 noAccess) ?_
  exact .empty

theorem resetConfirmed (e : Loaded l a) (h : Sweep (origin := origin) l a q k m u z s 664) :
    ∃ t, Path engine .linuxRV a.b (resetConfirmedLog a.b) s t ∧
      Sweep (origin := origin) l a q k m u z t (if wordAt u (a.b.connection+72) &&& 8 ≠ 0 then 702 else 676) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 664 := act.atSite
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  have src0 : HasWord u0 9 (a.b.connection) := act.connection
  have base0 : reg u0 .x9 = a.b.connection := by
    change u0.regs.get? .x9 = some (a.b.connection) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (a.b.connection+72) 8 := ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (a.b.connection+72) 8 = wordAt u (a.b.connection+72) :=
    (mappedWord fit rfl).trans (h.bank.field g (d := 72) (by decide))
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst664 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 72 rfl (a.b.connection+72) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 664 u0 5 (wordAt u (a.b.connection+72))
  change At (origin := origin) (a := a) l u1 668 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 664,
    fetchWidth (address l.actualEntry 664) 664,[(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 5 (wordAt u (a.b.connection+72)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 668) p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst668 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 8 rfl
  let u2 := regStep l.actualEntry 668 u1 5 (wordAt u (a.b.connection+72) &&& 8)
  change At (origin := origin) (a := a) l u2 672 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 668,
    fetchWidth (address l.actualEntry 668) 668,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (wordAt u (a.b.connection+72) &&& 8) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 5) (rhs := 0) (target := 702) (by decide +kernel)
    (inst672 u2 (e.controls _ p2.frame).2.2)
    .ne 30 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : wordAt u (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 672 u2 (address l.actualEntry 702)
    change At (origin := origin) (a := a) l t 702 at pc
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 672,
      fetchWidth (address l.actualEntry 672) 672,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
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
    let t := skipStep l.actualEntry 672 u2
    change At (origin := origin) (a := a) l t 676 at pc
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 672,
      fetchWidth (address l.actualEntry 672) 672,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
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
