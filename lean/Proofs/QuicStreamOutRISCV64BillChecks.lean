import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Counters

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

def shortWriteLog (b : Buffers) : List Event :=
  [⟨address b.entry 980,fetchWidth (address b.entry 980) 980,[]⟩]

theorem shortWriteScope (e : Loaded l a) : Scoped .linuxRV a.b (shortWriteLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 980)
    (by change 980 + _ ≤ 1040;have := (fw 980).2;omega) (fw 980).1 noAccess) ?_
  exact .empty

theorem shortWrite (e : Loaded l a) (src : Billing l a s 980 q job n)
    (actual : n < 2^64) (request : job.count < 2^64) :
    ∃ t, Path engine .linuxRV a.b (shortWriteLog a.b) s t ∧
      Billing l a t (if n < job.count then 998 else 984) q job n := by
  have h := src.active
  have branch := one_bltu e h.atSite (lhs := 10) (rhs := 12) (target := 998) (by decide +kernel)
    (inst980 s (e.controls _ h.atSite.frame).2.2) 18 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) src.actual src.count rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [shortWriteLog,e.located.entry]
  by_cases yes : n < job.count
  · simp only [wordNat actual,wordNat request,decide_eq_true_eq,if_pos yes] at branch ⊢
    exact ⟨_,branch.1.path,h.jumpNext branch.2,src.snapshot,jump_keeps src.actual (by decide) (by decide),
      jump_keeps src.flag (by decide) (by decide),jump_keeps src.count (by decide) (by decide)⟩
  · simp only [wordNat actual,wordNat request,decide_eq_true_eq,if_neg yes] at branch ⊢
    exact ⟨_,branch.1.path,h.skipNext branch.2,src.snapshot,skip_keeps src.actual (by decide) (by decide),
      skip_keeps src.flag (by decide) (by decide),skip_keeps src.count (by decide) (by decide)⟩

def withoutFinLog (b : Buffers) : List Event :=
  [⟨address b.entry 984,fetchWidth (address b.entry 984) 984,[]⟩]

theorem withoutFinScope (e : Loaded l a) : Scoped .linuxRV a.b (withoutFinLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 984)
    (by change 984 + _ ≤ 1040;have := (fw 984).2;omega) (fw 984).1 noAccess) ?_
  exact .empty

theorem withoutFin (e : Loaded l a) (src : Billing l a s 984 q job n) :
    ∃ t, Path engine .linuxRV a.b (withoutFinLog a.b) s t ∧
      Billing l a t (if job.fin = false then 998 else 986) q job n := by
  have h := src.active
  have branch := one_branch e h.atSite (lhs := 11) (rhs := 0) (target := 998) (by decide +kernel)
    (inst984 s (e.controls _ h.atSite.frame).2.1) .eq 14 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) src.flag rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.eq.holds (finWord job.fin) 0 = decide (job.fin = false) := by
    cases job.fin <;> decide
  rw [withoutFinLog,e.located.entry]
  by_cases yes : job.fin = false
  · simp only [test,decide_eq_true_eq,if_pos yes] at branch ⊢
    exact ⟨_,branch.1.path,h.jumpNext branch.2,src.snapshot,jump_keeps src.actual (by decide) (by decide),
      jump_keeps src.flag (by decide) (by decide),jump_keeps src.count (by decide) (by decide)⟩
  · simp only [test,decide_eq_true_eq,if_neg yes] at branch ⊢
    exact ⟨_,branch.1.path,h.skipNext branch.2,src.snapshot,skip_keeps src.actual (by decide) (by decide),
      skip_keeps src.flag (by decide) (by decide),skip_keeps src.count (by decide) (by decide)⟩

end Quic.StreamOut.RISCV64
