import Proofs.QuicOnAckRISCV64ClockCheck
import Proofs.QuicOnAckRISCV64Below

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

def orderedCheckLog (b : Buffers) : List Event :=
  [⟨address b.entry 480,fetchWidth (address b.entry 480) 480,[(.read,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 482,fetchWidth (address b.entry 482) 482,[]⟩]

theorem orderedCheckScope (e : Loaded l a) : Scoped .linuxRV a.b (orderedCheckLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 480)
    (by change 480 + _ ≤ 752;have := (fw 480).2;omega) (fw 480).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 112,8)) (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.frameWord (off := 112) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 482)
    (by change 482 + _ ≤ 752;have := (fw 482).2;omega) (fw 482).1 noAccess) ?_
  exact .empty


theorem orderedCheck (e : Loaded l a) (h : Sweep l a q k m u z s 480)
    (now : HasWord s 5 (receivedAt a.b u)) (sent : z.stamp = some v) :
    ∃ t, Path engine .linuxRV a.b (orderedCheckLog a.b) s t ∧
      Sweep l a q k m u z t (if (receivedAt a.b u).toNat < v.toNat then 518 else 486) ∧
      HasWord t 5 (receivedAt a.b u) ∧ HasWord t 6 v := by
  have act := h.active
  let u0 := s
  have g := e.geometry
  have seen : (112,v) ∈ localSlots a q k m z := by simp [localSlots,sent]
  have slot := h.bank.aligned _ _ seen
  have fit := subvalid g.scratch slot.1
  have p0 := act.atSite
  have src0 : HasWord u0 2 (a.b.fp .linuxRV) := act.sp
  have base0 : reg u0 .x2 = a.b.fp .linuxRV := by
    change u0.regs.get? .x2 = some (a.b.fp .linuxRV) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (a.b.fp .linuxRV+112) 8 := ⟨by decide,slot.2.2,.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) slot.1)))⟩
  have val0 : mappedBytes (mapping a u0) (a.b.fp .linuxRV+112) 8 = v :=
    (mappedWord fit rfl).trans (h.bank.value _ _ seen)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 6) (by decide +kernel)
    (inst480 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 112 rfl (a.b.fp .linuxRV+112) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 480 u0 6 (v)
  change At (a := a) l u1 482 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 480,
    fetchWidth (address l.actualEntry 480) 480,[(.read,reg u0 .x2+112,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 6 (v) := word_set (validReg _ (by decide)) _
  have cur : HasWord u1 5 (receivedAt a.b u) := now.regKeep (by decide)
  have br := one_below e p1 (lhs := 5) (rhs := 6) (target := 518) (by decide +kernel)
    (inst482 u1 (e.controls _ p1.frame).2.2)
    (36) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    cur h1 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq] at br
  by_cases take : (receivedAt a.b u).toNat < v.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 482 u1 (address l.actualEntry 518)
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 482,
      fetchWidth (address l.actualEntry 482) 482,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,jump_keeps cur (by decide) (by decide),jump_keeps h1 (by decide) (by decide)⟩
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
    let t := skipStep l.actualEntry 482 u1
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 482,
      fetchWidth (address l.actualEntry 482) 482,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,skip_keeps cur (by decide) (by decide),skip_keeps h1 (by decide) (by decide)⟩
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

end Quic.OnAck.RISCV64
