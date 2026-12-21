import Proofs.QuicOnAckRISCV64Notice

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

theorem upper406 (e : Loaded l a) (h : At (a := a) l s 406) :
    Runs a [observe (address l.actualEntry 406) 406 s] s
        (regStep l.actualEntry 406 s 6 67108864) ∧
      At (a := a) l (regStep l.actualEntry 406 s 6 67108864) 410 := by
  apply one_reg e h (by decide +kernel) (inst406 s (e.controls _ h.frame).2.2)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instruction.UTYPE (16384,r 6,.LUI))) =
      .UTYPE (16384,r 6,.LUI) := rfl
  change (executeLeaf (.UTYPE (16384,r 6,.LUI))).run _ = _
  unfold executeLeaf
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 6 (validReg _ (by decide)) _]
  rfl

def flightLog (b : Buffers) : List Event :=
  [⟨address b.entry 406,fetchWidth (address b.entry 406) 406,[]⟩,
   ⟨address b.entry 410,fetchWidth (address b.entry 410) 410,[]⟩,
   ⟨address b.entry 414,fetchWidth (address b.entry 414) 414,[]⟩]

theorem flightScope (e : Loaded l a) : Scoped .linuxRV a.b (flightLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 406)
    (by change 406 + _ ≤ 752;have := (fw 406).2;omega) (fw 406).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 410)
    (by change 410 + _ ≤ 752;have := (fw 410).2;omega) (fw 410).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 414)
    (by change 414 + _ ≤ 752;have := (fw 414).2;omega) (fw 414).1 noAccess) ?_
  exact .empty

theorem flight (e : Loaded l a) (h : Candidate l a q k m u z v n row s 406) :
    ∃ t, Path engine .linuxRV a.b (flightLog a.b) s t ∧
      Candidate l a q k m u z v n row t (if row.info &&& 67108864 = 0 then 430 else 418) := by
  have act := h.cursor.sweep.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := upper406 e p0
  let u1 := regStep l.actualEntry 406 u0 6 (67108864)
  change At (a := a) l u1 410 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 406,
    fetchWidth (address l.actualEntry 406) 406,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 6 (67108864) := word_set (validReg _ (by decide)) _
  have info : HasWord u1 5 row.info := h.info.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_and e p1 (lhs := 5) (rhs := 6) (dst := 6) (by decide +kernel)
    (inst410 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ info h1 rfl
  let u2 := regStep l.actualEntry 410 u1 6 (row.info &&& 67108864)
  change At (a := a) l u2 414 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 410,
    fetchWidth (address l.actualEntry 410) 410,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (row.info &&& 67108864) := word_set (validReg _ (by decide)) _
  have br := one_branch e p2 (lhs := 6) (rhs := 0) (target := 430) (by decide +kernel)
    (inst414 u2 (e.controls _ p2.frame).2.2)
    .eq (16) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : row.info &&& 67108864 = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 414 u2 (address l.actualEntry 430)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 414,
      fetchWidth (address l.actualEntry 414) 414,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.cursor.sweep.batch
    · exact h.cursor.sweep.selected
    · exact h.cursor.index
    · exact h.ptr
    · exact h.info
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 414 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 414,
      fetchWidth (address l.actualEntry 414) 414,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append r2),⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.cursor.sweep.batch
    · exact h.cursor.sweep.selected
    · exact h.cursor.index
    · exact h.ptr
    · exact h.info

end Quic.OnAck.RISCV64
