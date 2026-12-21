import Proofs.QuicOnAckRISCV64RecordFlags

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

def recordTopLog (b : Buffers) : List Event :=
  [⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[(.read,b.ranges+8,8)]⟩,
   ⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[]⟩]

theorem recordTopScope (e : Loaded l a) (fit : 16 ≤ a.b.rangeExtent) : Scoped .linuxRV a.b (recordTopLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 388)
    (by change 388 + _ ≤ 752;have := (fw 388).2;omega) (fw 388).1 (singleAccess
      (x := (.read,a.b.ranges+8,8)) (.inr (.inr (.inl (g.rangeHit (d := 8) fit)))))) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 752;have := (fw 392).2;omega) (fw 392).1 noAccess) ?_
  exact .empty

theorem recordTop (e : Loaded l a) (h : Pending l a q k m u z v n row s 388)
    (fit : 16 ≤ a.b.rangeExtent) :
    ∃ t, Path engine .linuxRV a.b (recordTopLog a.b) s t ∧
      Pending l a q k m u z v n row t (if row.number ≠ largest a.b u then 406 else 396) := by
  have g := e.geometry
  have act := h.1.cursor.sweep.active
  have hit := g.rangeHit (d := 8) fit
  have size8 := subvalid g.pairs hit
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 19 (a.b.ranges) := act.ranges
  have base0 : reg u0 .x19 = a.b.ranges := by
    change u0.regs.get? .x19 = some (a.b.ranges) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (a.b.ranges+8) 8 := ⟨by decide,g.rangeAligned (d := 8) fit (by decide),.inr (.inr (.inl hit))⟩
  have val0 : mappedBytes (mapping a u0) (a.b.ranges+8) 8 = largest a.b u :=
    (mappedWord size8 rfl).trans (h.1.cursor.sweep.bank.largest g fit)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 19) (dst := 29) (by decide +kernel)
    (inst388 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 8 rfl (a.b.ranges+8) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 388 u0 29 (largest a.b u)
  change At (a := a) l u1 392 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 388,
    fetchWidth (address l.actualEntry 388) 388,[(.read,reg u0 .x19+8,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 29 (largest a.b u) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 6) (rhs := 29) (target := 406) (by decide +kernel)
    (inst392 u1 (e.controls _ p1.frame).2.2)
    .ne (14) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h.2.regKeep (by decide)) h1 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : row.number ≠ largest a.b u
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 392 u1 (address l.actualEntry 406)
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 392,
      fetchWidth (address l.actualEntry 392) 392,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,⟨⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.1.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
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
    let t := skipStep l.actualEntry 392 u1
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 392,
      fetchWidth (address l.actualEntry 392) 392,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,⟨⟨⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.1.cursor.sweep.bank,?_,?_⟩,?_⟩,?_,?_⟩,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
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
