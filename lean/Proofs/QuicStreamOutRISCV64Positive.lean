import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64MoveSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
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


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def positiveLossLog (b : Buffers) : List Event :=
  [⟨address b.entry 686,fetchWidth (address b.entry 686) 686,[]⟩]

theorem positiveLossScope (e : Loaded l a) : Scoped .linuxRV a.b (positiveLossLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 686)
    (by change 686 + _ ≤ 1040;have := (fw 686).2;omega) (fw 686).1 noAccess) ?_
  exact .empty


theorem positiveLoss (e : Loaded l a) (src : DataAt l a s 686 q)
    (actual : HasNat s 10 n) (positive : 0 < n) :
    ∃ t, Path engine .linuxRV a.b (positiveLossLog a.b) s t ∧
      DataAt l a t 690 q ∧ HasNat t 10 n := by
  have h := src.1
  obtain ⟨v,hv,value⟩ := actual
  have nz : v ≠ 0 := by rw [ne_eq,← BitVec.toNat_inj,value];exact Nat.ne_of_gt positive
  have branch := one_branch e h.atSite (lhs := 10) (rhs := 0) (target := 998) (by decide +kernel)
    (inst686 s (e.controls _ h.atSite.frame).2.2) .eq 312 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) hv rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.eq.holds v 0 = false := decide_eq_false nz
  simp only [test,Bool.false_eq_true,if_false] at branch
  rw [positiveLossLog,e.located.entry]
  exact ⟨_,branch.1.path,src.step (h.skipNext branch.2) rfl,
    ⟨v,skip_keeps hv (by decide) (by decide),value⟩⟩

end Quic.StreamOut.RISCV64
