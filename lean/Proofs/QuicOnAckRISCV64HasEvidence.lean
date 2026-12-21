import Proofs.QuicOnAckRISCV64Scans
import Proofs.QuicOnAckRISCV64SampleSites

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

def anyEvidenceLog (b : Buffers) : List Event :=
  [⟨address b.entry 456,fetchWidth (address b.entry 456) 456,[]⟩]

theorem anyEvidenceScope (e : Loaded l a) : Scoped .linuxRV a.b (anyEvidenceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 456)
    (by change 456 + _ ≤ 752;have := (fw 456).2;omega) (fw 456).1 noAccess) ?_
  exact .empty


theorem anyEvidence (e : Loaded l a) (h : Sweep l a q k m u z s 456) :
    ∃ t, Path engine .linuxRV a.b (anyEvidenceLog a.b) s t ∧
      Sweep l a q k m u z t (if z.flags = 0 then 720 else 460) := by
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  have br := one_branch e p0 (lhs := 23) (rhs := 0) (target := 720) (by decide +kernel)
    (inst456 u0 (e.controls _ p0.frame).2.2)
    .eq (264) _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h.batch rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases take : z.flags = 0
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 456 u0 (address l.actualEntry 720)
    have r0 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 456,
      fetchWidth (address l.actualEntry 456) 456,[]⟩] u0 t at r0
    rw [← e.located.entry] at r0
    refine ⟨t,r0,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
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
    let t := skipStep l.actualEntry 456 u0
    have r0 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 456,
      fetchWidth (address l.actualEntry 456) 456,[]⟩] u0 t at r0
    rw [← e.located.entry] at r0
    refine ⟨t,r0,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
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
