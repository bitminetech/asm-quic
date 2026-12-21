import Proofs.QuicOnAckRISCV64Seek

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

structure Covered (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID)
    (m u : Bytes) (z : Evidence) (v n : Address) (row : Receipt) (s : RAMMachine) (i : Nat) : Prop where
  walk : Walking l a q k m u z v n s i
  number : HasWord s 28 row.number
  info : HasWord s 7 row.info

def freshLog (b : Buffers) : List Event :=
  [⟨address b.entry 226,fetchWidth (address b.entry 226) 226,[]⟩,
   ⟨address b.entry 230,fetchWidth (address b.entry 230) 230,[]⟩,
   ⟨address b.entry 232,fetchWidth (address b.entry 232) 232,[]⟩]

theorem freshScope (e : Loaded l a) : Scoped .linuxRV a.b (freshLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 226)
    (by change 226 + _ ≤ 752;have := (fw 226).2;omega) (fw 226).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 230)
    (by change 230 + _ ≤ 752;have := (fw 230).2;omega) (fw 230).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by change 232 + _ ≤ 752;have := (fw 232).2;omega) (fw 232).1 noAccess) ?_
  exact .empty

theorem fresh (e : Loaded l a) (h : Covered l a q k m u z v n row s 226)
    :
    ∃ t, Path engine .linuxRV a.b (freshLog a.b) s t ∧
      Covered l a q k m u z v n row t (if row.info &&& 12 ≠ 8 then 258 else 236) := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_andi e (off := 226) p0 (src := 7) (dst := 29) (by decide +kernel)
    (inst226 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.info 12 rfl
  let u1 := regStep l.actualEntry 226 u0 29 (row.info &&& 12)
  change At (a := a) l u1 230 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 226,
    fetchWidth (address l.actualEntry 226) 226,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 29 (row.info &&& 12) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 230) p1 (src := 0) (dst := 30) (by decide +kernel)
    (inst230 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u2 := regStep l.actualEntry 230 u1 30 (8)
  change At (a := a) l u2 232 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 230,
    fetchWidth (address l.actualEntry 230) 230,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 30 (8) := word_set (validReg _ (by decide)) _
  have mask : HasWord u2 29 (row.info &&& 12) := h1.regKeep (by decide)
  have br := one_branch e p2 (lhs := 29) (rhs := 30) (target := 258) (by decide +kernel)
    (inst232 u2 (e.controls _ p2.frame).2.2)
    .ne (26) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    mask h2 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : row.info &&& 12 ≠ 8
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 232 u2 (address l.actualEntry 258)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 232,
      fetchWidth (address l.actualEntry 232) 232,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.walk.sweep.bank,?_,?_⟩,?_,?_⟩,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.walk.sweep.batch
    · exact h.walk.sweep.selected
    · exact h.walk.ptr
    · exact h.walk.left
    · exact h.number
    · exact h.info
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 232 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 232,
      fetchWidth (address l.actualEntry 232) 232,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.walk.sweep.bank,?_,?_⟩,?_,?_⟩,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.walk.sweep.batch
    · exact h.walk.sweep.selected
    · exact h.walk.ptr
    · exact h.walk.left
    · exact h.number
    · exact h.info

end Quic.OnAck.RISCV64
