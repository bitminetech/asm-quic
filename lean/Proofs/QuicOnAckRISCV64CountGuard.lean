import Proofs.QuicOnAckRISCV64Indexed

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

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.StreamFree.Registered (subinside)

def retireGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 274,fetchWidth (address b.entry 274) 274,[]⟩,
   ⟨address b.entry 278,fetchWidth (address b.entry 278) 278,[(.read,b.connection+2216,8)]⟩,
   ⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[]⟩]

theorem retireGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (retireGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 274)
    (by change 274 + _ ≤ 752;have := (fw 274).2;omega) (fw 274).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 278)
    (by change 278 + _ ≤ 752;have := (fw 278).2;omega) (fw 278).1 (singleAccess
      (x := (.read,a.b.connection+2216,8)) (.inl (g.connHit (d := 2216) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 282)
    (by change 282 + _ ≤ 752;have := (fw 282).2;omega) (fw 282).1 noAccess) ?_
  exact .empty

theorem retireGuard (e : Loaded l a) (h : Indexed (origin := origin) l a q k m u z n s 274)
    (count : wordAt u (a.b.connection+2216) = v) :
    ∃ t, Path engine .linuxRV a.b (retireGuardLog a.b) s t ∧
      if v.toNat ≤ n.toNat then Sweep (origin := origin) l a q k m u z t 456
      else Indexed (origin := origin) l a q k m u z n t 286 := by
  have g := e.geometry
  have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
  have val := (h.sweep.bank.field g (d := 2216) (by decide)).trans count
  have act := h.sweep.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 274 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 274) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst274 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 274 u0 31 (a.b.connection+2047)
  change At (origin := origin) (a := a) l u1 278 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 274,
    fetchWidth (address l.actualEntry 274) 274,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 31 (a.b.connection+2047) := h1
  have base1 : reg u1 .x31 = a.b.connection+2047 := by
    change u1.regs.get? .x31 = some (a.b.connection+2047) at src1
    simp [reg,src1]
  have rd1 : canRead a.b (a.b.connection+2216) 8 := ⟨by decide,g.connAligned (d := 2216) (by decide) (by decide),.inl hit⟩
  have val1 : mappedBytes (mapping a u1) (a.b.connection+2216) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans (val)
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 5) (by decide +kernel)
    (inst278 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 169 rfl (a.b.connection+2216) (by rw [BitVec.add_assoc];rfl) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 278 u1 5 (v)
  change At (origin := origin) (a := a) l u2 282 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 278,
    fetchWidth (address l.actualEntry 278) 278,[(.read,reg u1 .x31+169,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,base1,BitVec.add_assoc] at r1
  have h2 : HasWord u2 5 (v) := word_set (validReg _ (by decide)) _
  have ix : HasWord u2 22 n := (h.index.regKeep (by decide)).regKeep (by decide)
  have br := one_branch e p2 (lhs := 22) (rhs := 5) (target := 456) (by decide +kernel)
    (inst282 u2 (e.controls _ p2.frame).2.2)
    .ge (174) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    ix h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v.toNat ≤ n.toNat
  · rw [if_pos take,if_pos take] at br
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 282 u2 (address l.actualEntry 456)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 282,
      fetchWidth (address l.actualEntry 282) 282,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_pos take]
    refine ⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
  · rw [if_neg take,if_neg take] at br
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 282 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 282,
      fetchWidth (address l.actualEntry 282) 282,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_neg take]
    refine ⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.index

def growthGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 544,fetchWidth (address b.entry 544) 544,[]⟩,
   ⟨address b.entry 548,fetchWidth (address b.entry 548) 548,[(.read,b.connection+2216,8)]⟩,
   ⟨address b.entry 552,fetchWidth (address b.entry 552) 552,[]⟩]

theorem growthGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (growthGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 544)
    (by change 544 + _ ≤ 752;have := (fw 544).2;omega) (fw 544).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 548)
    (by change 548 + _ ≤ 752;have := (fw 548).2;omega) (fw 548).1 (singleAccess
      (x := (.read,a.b.connection+2216,8)) (.inl (g.connHit (d := 2216) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 552)
    (by change 552 + _ ≤ 752;have := (fw 552).2;omega) (fw 552).1 noAccess) ?_
  exact .empty

theorem growthGuard (e : Loaded l a) (h : Indexed (origin := origin) l a q k m u z n s 544)
    (count : wordAt u (a.b.connection+2216) = v) :
    ∃ t, Path engine .linuxRV a.b (growthGuardLog a.b) s t ∧
      if v.toNat ≤ n.toNat then Sweep (origin := origin) l a q k m u z t 638
      else Indexed (origin := origin) l a q k m u z n t 556 := by
  have g := e.geometry
  have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
  have val := (h.sweep.bank.field g (d := 2216) (by decide)).trans count
  have act := h.sweep.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 544 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 544) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst544 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 544 u0 31 (a.b.connection+2047)
  change At (origin := origin) (a := a) l u1 548 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 544,
    fetchWidth (address l.actualEntry 544) 544,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 31 (a.b.connection+2047) := h1
  have base1 : reg u1 .x31 = a.b.connection+2047 := by
    change u1.regs.get? .x31 = some (a.b.connection+2047) at src1
    simp [reg,src1]
  have rd1 : canRead a.b (a.b.connection+2216) 8 := ⟨by decide,g.connAligned (d := 2216) (by decide) (by decide),.inl hit⟩
  have val1 : mappedBytes (mapping a u1) (a.b.connection+2216) 8 = v :=
    (mappedWord (subvalid g.state hit) rfl).trans (val)
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 5) (by decide +kernel)
    (inst548 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 169 rfl (a.b.connection+2216) (by rw [BitVec.add_assoc];rfl) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 548 u1 5 (v)
  change At (origin := origin) (a := a) l u2 552 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 548,
    fetchWidth (address l.actualEntry 548) 548,[(.read,reg u1 .x31+169,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,base1,BitVec.add_assoc] at r1
  have h2 : HasWord u2 5 (v) := word_set (validReg _ (by decide)) _
  have ix : HasWord u2 22 n := (h.index.regKeep (by decide)).regKeep (by decide)
  have br := one_branch e p2 (lhs := 22) (rhs := 5) (target := 638) (by decide +kernel)
    (inst552 u2 (e.controls _ p2.frame).2.2)
    .ge (86) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    ix h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : v.toNat ≤ n.toNat
  · rw [if_pos take,if_pos take] at br
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 552 u2 (address l.actualEntry 638)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 552,
      fetchWidth (address l.actualEntry 552) 552,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_pos take]
    refine ⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
  · rw [if_neg take,if_neg take] at br
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 552 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 552,
      fetchWidth (address l.actualEntry 552) 552,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_neg take]
    refine ⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.sweep.batch
    · exact h.sweep.selected
    · exact h.index

end Quic.OnAck.RISCV64
