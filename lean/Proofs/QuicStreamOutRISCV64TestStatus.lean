import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64DispatchSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (Condition reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def testStatusLog (b : Buffers) : List Event :=
  [⟨address b.entry 928,fetchWidth (address b.entry 928) 928,[]⟩]

theorem testStatusScope (e : Loaded l a) : Scoped .linuxRV a.b (testStatusLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 928)
    (by change 928 + _ ≤ 1040;have := (fw 928).2;omega) (fw 928).1 noAccess) ?_
  exact .empty


theorem testStatus (e : Loaded l a) (src : Dispatched l a q job sel tag ans s) :
    ∃ t, Path engine .linuxRV a.b (testStatusLog a.b) s t ∧
      Active l a t (if reply ans = .failed then 998 else 930) q.wire.length ∧
      bytes a t = bytes a s ∧ HasWord t 22 sel.word := by
  have h := src.active
  have take : BitVec.ofNat 64 ans.status ≠ 0 ↔ reply ans = .failed := by
    cases ans <;> simp [reply,StreamFrame.Result.status]
  have branch := one_branch e h.atSite (lhs := 10) (rhs := 0) (target := 998) (by decide +kernel)
    (inst928 s (e.controls _ h.atSite.frame).2.1) .ne 70 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) src.status rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.ne.holds (BitVec.ofNat 64 ans.status) 0 = decide (reply ans = .failed) := by
    change decide (BitVec.ofNat 64 ans.status ≠ 0) = _
    exact decide_eq_decide.mpr take
  rw [testStatusLog,e.located.entry]
  by_cases no : reply ans = .failed
  · simp only [test,decide_eq_true_eq,if_pos no] at branch ⊢
    exact ⟨_,branch.1.path,h.jumpNext branch.2,rfl,jump_keeps src.selector (by decide) (by decide)⟩
  · simp only [test,decide_eq_true_eq,if_neg no] at branch ⊢
    exact ⟨_,branch.1.path,h.skipNext branch.2,rfl,skip_keeps src.selector (by decide) (by decide)⟩

end Quic.StreamOut.RISCV64
