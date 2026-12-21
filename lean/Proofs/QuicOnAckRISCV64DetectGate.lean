import Proofs.QuicOnAckRISCV64SamplePath
import Proofs.QuicOnAckRISCV64DetectionSites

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

def detectGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 518,fetchWidth (address b.entry 518) 518,[]⟩,
   ⟨address b.entry 522,fetchWidth (address b.entry 522) 522,[]⟩]

theorem detectGateScope (e : Loaded l a) : Scoped .linuxRV a.b (detectGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 518)
    (by change 518 + _ ≤ 752;have := (fw 518).2;omega) (fw 518).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 522)
    (by change 522 + _ ≤ 752;have := (fw 522).2;omega) (fw 522).1 noAccess) ?_
  exact .empty


theorem detectGate (e : Loaded l a) (h : Sweep l a q k m u z s 518) :
    ∃ t, Path engine .linuxRV a.b (detectGateLog a.b) s t ∧
      Sweep l a q k m u z t (if z.flags &&& 1 = 0 then 710 else 526) := by
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_andi e (off := 518) p0 (src := 23) (dst := 5) (by decide +kernel)
    (inst518 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.batch 1 rfl
  let u1 := regStep l.actualEntry 518 u0 5 (z.flags &&& 1)
  change At (a := a) l u1 522 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 518,
    fetchWidth (address l.actualEntry 518) 518,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (z.flags &&& 1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 5) (rhs := 0) (target := 710) (by decide +kernel)
    (inst522 u1 (e.controls _ p1.frame).2.2)
    .eq (188) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h1 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : z.flags &&& 1 = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 522 u1 (address l.actualEntry 710)
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 522,
      fetchWidth (address l.actualEntry 522) 522,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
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
    let t := skipStep l.actualEntry 522 u1
    have r1 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 522,
      fetchWidth (address l.actualEntry 522) 522,[]⟩] u1 t at r1
    rw [← e.located.entry] at r1
    refine ⟨t,r0.append r1,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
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
