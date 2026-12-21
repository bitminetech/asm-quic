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

def sentinelLog (b : Buffers) : List Event :=
  [⟨address b.entry 94,fetchWidth (address b.entry 94) 94,[]⟩,
   ⟨address b.entry 96,fetchWidth (address b.entry 96) 96,[]⟩]

theorem sentinelScope (e : Loaded l a) : Scoped .linuxRV a.b (sentinelLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 94)
    (by change 94 + _ ≤ 752;have := (fw 94).2;omega) (fw 94).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by change 96 + _ ≤ 752;have := (fw 96).2;omega) (fw 96).1 noAccess) ?_
  exact .empty

theorem sentinel (e : Loaded l a) (h : Comparing l a q k m s 94) :
    ∃ t, Path engine .linuxRV a.b (sentinelLog a.b) s t ∧
      Comparing l a q k m t (if (prior a.b m k) ≠ -1 then 132 else 100) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 94 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 94) p0 (src := 0) (dst := 7) (by decide +kernel)
    (inst94 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u1 := regStep l.actualEntry 94 u0 7 (-1)
  change At (a := a) l u1 96 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 94,
    fetchWidth (address l.actualEntry 94) 94,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 7 (-1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 6) (rhs := 7) (target := 132) (by decide +kernel)
    (inst96 u1 (e.controls _ p1.frame).2.2)
    .ne 36 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h.old.regKeep (by decide)) h1 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : (prior a.b m k) ≠ -1
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 96 u1 (address l.actualEntry 132)
    change At (a := a) l t 132 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 96,
      fetchWidth (address l.actualEntry 96) 96,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 96 u1
    change At (a := a) l t 100 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 96,
      fetchWidth (address l.actualEntry 96) 96,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old

def peerSpaceLog (b : Buffers) : List Event :=
  [⟨address b.entry 100,fetchWidth (address b.entry 100) 100,[]⟩,
   ⟨address b.entry 102,fetchWidth (address b.entry 102) 102,[]⟩]

theorem peerSpaceScope (e : Loaded l a) : Scoped .linuxRV a.b (peerSpaceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 100)
    (by change 100 + _ ≤ 752;have := (fw 100).2;omega) (fw 100).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 102)
    (by change 102 + _ ≤ 752;have := (fw 102).2;omega) (fw 102).1 noAccess) ?_
  exact .empty

theorem peerSpace (e : Loaded l a) (h : Comparing l a q k m s 100) :
    ∃ t, Path engine .linuxRV a.b (peerSpaceLog a.b) s t ∧
      Comparing l a q k m t (if q.space ≠ 1 then 136 else 106) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 100 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 100) p0 (src := 0) (dst := 7) (by decide +kernel)
    (inst100 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u1 := regStep l.actualEntry 100 u0 7 (1)
  change At (a := a) l u1 102 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 100,
    fetchWidth (address l.actualEntry 100) 100,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 7 (1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 18) (rhs := 7) (target := 136) (by decide +kernel)
    (inst102 u1 (e.controls _ p1.frame).2.2)
    .ne 34 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (act.space.regKeep (by decide)) h1 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : q.space ≠ 1
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 102 u1 (address l.actualEntry 136)
    change At (a := a) l t 136 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 102,
      fetchWidth (address l.actualEntry 102) 102,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 102 u1
    change At (a := a) l t 106 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 102,
      fetchWidth (address l.actualEntry 102) 102,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old

def peerRoleLog (b : Buffers) : List Event :=
  [⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 110,fetchWidth (address b.entry 110) 110,[]⟩]

theorem peerRoleScope (e : Loaded l a) : Scoped .linuxRV a.b (peerRoleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 106)
    (by change 106 + _ ≤ 752;have := (fw 106).2;omega) (fw 106).1 (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connHit (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 110)
    (by change 110 + _ ≤ 752;have := (fw 110).2;omega) (fw 110).1 noAccess) ?_
  exact .empty

theorem peerRole (e : Loaded l a) (h : Comparing l a q k m s 106) :
    ∃ t, Path engine .linuxRV a.b (peerRoleLog a.b) s t ∧
      Comparing l a q k m t (if wordAt m (a.b.connection+16) ≠ 0 then 136 else 114) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 106 := act.atSite
  have hit := g.connHit (d := 16) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  have src0 : HasWord u0 9 (a.b.connection) := act.connection
  have base0 : reg u0 .x9 = a.b.connection := by
    change u0.regs.get? .x9 = some (a.b.connection) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (a.b.connection+16) 8 := ⟨by decide,g.connAligned (d := 16) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (a.b.connection+16) 8 = wordAt m (a.b.connection+16) :=
    (mappedWord fit rfl).trans (h.bank.field g (d := 16) (by decide))
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 7) (by decide +kernel)
    (inst106 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 16 rfl (a.b.connection+16) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 106 u0 7 (wordAt m (a.b.connection+16))
  change At (a := a) l u1 110 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 106,
    fetchWidth (address l.actualEntry 106) 106,[(.read,reg u0 .x9+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 7 (wordAt m (a.b.connection+16)) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 7) (rhs := 0) (target := 136) (by decide +kernel)
    (inst110 u1 (e.controls _ p1.frame).2.2)
    .ne 26 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h1 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : wordAt m (a.b.connection+16) ≠ 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 110 u1 (address l.actualEntry 136)
    change At (a := a) l t 136 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 110,
      fetchWidth (address l.actualEntry 110) 110,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 110 u1
    change At (a := a) l t 114 at pc
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 110,
      fetchWidth (address l.actualEntry 110) 110,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append (r1),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old

def confirmedLog (b : Buffers) : List Event :=
  [⟨address b.entry 114,fetchWidth (address b.entry 114) 114,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 118,fetchWidth (address b.entry 118) 118,[]⟩,
   ⟨address b.entry 122,fetchWidth (address b.entry 122) 122,[]⟩]

theorem confirmedScope (e : Loaded l a) : Scoped .linuxRV a.b (confirmedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 114)
    (by change 114 + _ ≤ 752;have := (fw 114).2;omega) (fw 114).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 118)
    (by change 118 + _ ≤ 752;have := (fw 118).2;omega) (fw 118).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 122)
    (by change 122 + _ ≤ 752;have := (fw 122).2;omega) (fw 122).1 noAccess) ?_
  exact .empty

theorem confirmed (e : Loaded l a) (h : Comparing l a q k m s 114) :
    ∃ t, Path engine .linuxRV a.b (confirmedLog a.b) s t ∧
      Comparing l a q k m t (if wordAt m (a.b.connection+72) &&& 8 ≠ 0 then 136 else 126) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 114 := act.atSite
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  have src0 : HasWord u0 9 (a.b.connection) := act.connection
  have base0 : reg u0 .x9 = a.b.connection := by
    change u0.regs.get? .x9 = some (a.b.connection) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (a.b.connection+72) 8 := ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (a.b.connection+72) 8 = wordAt m (a.b.connection+72) :=
    (mappedWord fit rfl).trans (h.bank.field g (d := 72) (by decide))
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 7) (by decide +kernel)
    (inst114 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 72 rfl (a.b.connection+72) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 114 u0 7 (wordAt m (a.b.connection+72))
  change At (a := a) l u1 118 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 114,
    fetchWidth (address l.actualEntry 114) 114,[(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 7 (wordAt m (a.b.connection+72)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 118) p1 (src := 7) (dst := 7) (by decide +kernel)
    (inst118 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 8 rfl
  let u2 := regStep l.actualEntry 118 u1 7 (wordAt m (a.b.connection+72) &&& 8)
  change At (a := a) l u2 122 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 118,
    fetchWidth (address l.actualEntry 118) 118,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 7 (wordAt m (a.b.connection+72) &&& 8) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 7) (rhs := 0) (target := 136) (by decide +kernel)
    (inst122 u2 (e.controls _ p2.frame).2.2)
    .ne 14 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : wordAt m (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 122 u2 (address l.actualEntry 136)
    change At (a := a) l t 136 at pc
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 122,
      fetchWidth (address l.actualEntry 122) 122,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 122 u2
    change At (a := a) l t 126 at pc
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 122,
      fetchWidth (address l.actualEntry 122) 122,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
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
    · exact h.ptr
    · exact h.high
    · exact h.old

def olderLog (b : Buffers) : List Event :=
  [⟨address b.entry 132,fetchWidth (address b.entry 132) 132,[]⟩]

theorem olderScope (e : Loaded l a) : Scoped .linuxRV a.b (olderLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 132)
    (by change 132 + _ ≤ 752;have := (fw 132).2;omega) (fw 132).1 noAccess) ?_
  exact .empty

theorem older (e : Loaded l a) (h : Comparing l a q k m s 132) :
    ∃ t, Path engine .linuxRV a.b (olderLog a.b) s t ∧
      Comparing l a q k m t (if (largest a.b m).toNat ≤ (prior a.b m k).toNat then 140 else 136) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 132 := act.atSite
  have br := one_branch e p0 (lhs := 6) (rhs := 5) (target := 140) (by decide +kernel)
    (inst132 u0 (e.controls _ p0.frame).2.2)
    .ge 8 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h.old h.high rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : (largest a.b m).toNat ≤ (prior a.b m k).toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 132 u0 (address l.actualEntry 140)
    change At (a := a) l t 140 at pc
    have r0 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 132,
      fetchWidth (address l.actualEntry 132) 132,[]⟩] u0 t at r0
    rw [← e.located.entry] at r0
    refine ⟨t,r0,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.ptr
    · exact h.high
    · exact h.old
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 132 u0
    change At (a := a) l t 136 at pc
    have r0 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 132,
      fetchWidth (address l.actualEntry 132) 132,[]⟩] u0 t at r0
    rw [← e.located.entry] at r0
    refine ⟨t,r0,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.batch
    · exact h.ptr
    · exact h.high
    · exact h.old

end Quic.OnAck.RISCV64
