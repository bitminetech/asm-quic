import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64WantFin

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

variable {f : Bool} {n : Nat}

def testNewFinLog (b : Buffers) : List Event :=
  [⟨address b.entry 870,fetchWidth (address b.entry 870) 870,[]⟩]

theorem testNewFinScope (e : Loaded l a) : Scoped .linuxRV a.b (testNewFinLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 870)
    (by change 870 + _ ≤ 1040;have := (fw 870).2;omega) (fw 870).1 noAccess) ?_
  exact .empty

theorem testNewFin (e : Loaded l a) (credit : CreditAt l a s q 870 n)
    (flag : HasWord s 11 (finWord f)) :
    ∃ t, Path engine .linuxRV a.b (testNewFinLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q (if f = true then 874 else 872) n ∧ HasWord t 11 (finWord f) := by
  have h := credit.active
  obtain ⟨x,hx,sent⟩ := credit.sent
  obtain ⟨y,hy,count⟩ := credit.bytesLeft
  obtain ⟨z,hz,last⟩ := credit.last
  have branch := one_branch e h.atSite (lhs := 11) (rhs := 0) (target := 874) (by decide +kernel)
    (inst870 s (e.controls _ h.atSite.frame).2.1) .ne 4 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) flag rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.ne.holds (finWord f) 0 = decide (f = true) := by
    cases f <;> decide
  rw [testNewFinLog,e.located.entry]
  by_cases yes : f = true
  · simp only [test,decide_eq_true_eq,if_pos yes] at branch ⊢
    exact ⟨_,branch.1.path,rfl,⟨h.jumpNext branch.2,
      ⟨x,jump_keeps hx (by decide) (by decide),sent⟩,⟨z,jump_keeps hz (by decide) (by decide),last⟩,
      ⟨y,jump_keeps hy (by decide) (by decide),count⟩⟩,jump_keeps flag (by decide) (by decide)⟩
  · simp only [test,decide_eq_true_eq,if_neg yes] at branch ⊢
    exact ⟨_,branch.1.path,rfl,⟨h.skipNext branch.2,
      ⟨x,skip_keeps hx (by decide) (by decide),sent⟩,⟨z,skip_keeps hz (by decide) (by decide),last⟩,
      ⟨y,skip_keeps hy (by decide) (by decide),count⟩⟩,skip_keeps flag (by decide) (by decide)⟩

def testNewCountLog (b : Buffers) : List Event :=
  [⟨address b.entry 872,fetchWidth (address b.entry 872) 872,[]⟩]

theorem testNewCountScope (e : Loaded l a) : Scoped .linuxRV a.b (testNewCountLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 872)
    (by change 872 + _ ≤ 1040;have := (fw 872).2;omega) (fw 872).1 noAccess) ?_
  exact .empty

theorem testNewCount (e : Loaded l a) (credit : CreditAt l a s q 872 n)
    (flag : HasWord s 11 (finWord f)) :
    ∃ t, Path engine .linuxRV a.b (testNewCountLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt l a t q (if n = 0 then 998 else 874) n ∧ HasWord t 11 (finWord f) := by
  have h := credit.active
  obtain ⟨x,hx,sent⟩ := credit.sent
  obtain ⟨y,hy,count⟩ := credit.bytesLeft
  obtain ⟨z,hz,last⟩ := credit.last
  have branch := one_branch e h.atSite (lhs := 12) (rhs := 0) (target := 998) (by decide +kernel)
    (inst872 s (e.controls _ h.atSite.frame).2.1) .eq 126 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) hy rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.eq.holds y 0 = decide (n = 0) := by
    change decide (y = 0) = _
    apply decide_eq_decide.mpr
    rw [← BitVec.toNat_inj,count];rfl
  rw [testNewCountLog,e.located.entry]
  by_cases yes : n = 0
  · simp only [test,decide_eq_true_eq,if_pos yes] at branch ⊢
    exact ⟨_,branch.1.path,rfl,⟨h.jumpNext branch.2,
      ⟨x,jump_keeps hx (by decide) (by decide),sent⟩,⟨z,jump_keeps hz (by decide) (by decide),last⟩,
      ⟨y,jump_keeps hy (by decide) (by decide),count⟩⟩,jump_keeps flag (by decide) (by decide)⟩
  · simp only [test,decide_eq_true_eq,if_neg yes] at branch ⊢
    exact ⟨_,branch.1.path,rfl,⟨h.skipNext branch.2,
      ⟨x,skip_keeps hx (by decide) (by decide),sent⟩,⟨z,skip_keeps hz (by decide) (by decide),last⟩,
      ⟨y,skip_keeps hy (by decide) (by decide),count⟩⟩,skip_keeps flag (by decide) (by decide)⟩

end Quic.StreamOut.RISCV64
