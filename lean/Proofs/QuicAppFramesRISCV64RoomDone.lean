import Proofs.QuicAppFramesRISCV64ControlTests
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}


def roomDoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 80,fetchWidth (address b.entry 80) 80,[]⟩]

theorem roomDoneScope (e : Loaded l a) : Scoped .linuxRV a.b (roomDoneLog a.b) := by
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (e.geometry.observed (d := 80)
    (by change 80 + _ ≤ 774;have := (fw 80).2;omega) (fw 80).1 noAccess) .empty

theorem roomDone (e : Loaded l a) (h : Active l a s 80 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (roomDoneLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.q.room - n < 1 then 150 else 84) n := by
  have branch := one_branch e h.atSite (lhs := 19) (rhs := 20) (target := 150) (by decide +kernel)
    (inst80 s (e.controls _ h.atSite.frame).2.2) .eq 70 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.cursor h.limit rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.eq.holds (a.b.atByte n) (a.b.atByte a.b.q.room) = decide (a.b.q.room - n < 1) := by
    change decide (a.b.atByte n = a.b.atByte a.b.q.room) = _
    simp only [noRoom fit]
  simp only [test] at branch
  rw [roomDoneLog,e.located.entry]
  by_cases take : a.b.q.room - n < 1
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,branch.1.path,rfl,h.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,branch.1.path,rfl,h.skipNext branch.2⟩

end Quic.AppFrames.RISCV64
