import Proofs.QuicOnAckRISCV64SaveSend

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

def elicitsLog (b : Buffers) : List Event :=
  [⟨address b.entry 372,fetchWidth (address b.entry 372) 372,[]⟩,
   ⟨address b.entry 376,fetchWidth (address b.entry 376) 376,[]⟩,
   ⟨address b.entry 380,fetchWidth (address b.entry 380) 380,[]⟩]

theorem elicitsScope (e : Loaded l a) : Scoped .linuxRV a.b (elicitsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 372)
    (by change 372 + _ ≤ 752;have := (fw 372).2;omega) (fw 372).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 376)
    (by change 376 + _ ≤ 752;have := (fw 376).2;omega) (fw 376).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 380)
    (by change 380 + _ ≤ 752;have := (fw 380).2;omega) (fw 380).1 noAccess) ?_
  exact .empty

theorem elicits (e : Loaded l a) (h : Pending l a q k m u z v n row s 372) :
    ∃ t, Path engine .linuxRV a.b (elicitsLog a.b) s t ∧
      Pending l a q k m u z v n row t (if (row.info >>> 24) &&& 2 = 0 then 388 else 384) := by
  have act := h.1.cursor.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_srli e (off := 372) p0 (src := 5) (dst := 28) (by decide +kernel)
    (inst372 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.1.info 24 rfl
  let u1 := regStep l.actualEntry 372 u0 28 (row.info >>> 24)
  change At (a := a) l u1 376 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 372,
    fetchWidth (address l.actualEntry 372) 372,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 28 (row.info >>> 24) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e (off := 376) p1 (src := 28) (dst := 28) (by decide +kernel)
    (inst376 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 2 rfl
  let u2 := regStep l.actualEntry 376 u1 28 ((row.info >>> 24) &&& 2)
  change At (a := a) l u2 380 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 376,
    fetchWidth (address l.actualEntry 376) 376,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 28 ((row.info >>> 24) &&& 2) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 28) (rhs := 0) (target := 388) (by decide +kernel)
    (inst380 u2 (e.controls _ p2.frame).2.2)
    .eq (8) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : (row.info >>> 24) &&& 2 = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 380 u2 (address l.actualEntry 388)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 380,
      fetchWidth (address l.actualEntry 380) 380,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.1.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩,?_⟩⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.1.cursor.sweep.batch
    · exact h.1.cursor.sweep.selected
    · exact h.1.cursor.index
    · exact h.1.ptr
    · exact h.1.info
    · exact h.2
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 380 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 380,
      fetchWidth (address l.actualEntry 380) 380,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.1.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩,?_⟩⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.1.cursor.sweep.batch
    · exact h.1.cursor.sweep.selected
    · exact h.1.cursor.index
    · exact h.1.ptr
    · exact h.1.info
    · exact h.2

end Quic.OnAck.RISCV64
