import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Advance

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

variable {v : Address} {i : Nat}
def chooseLostLog (b : Buffers) : List Event :=
  [⟨address b.entry 938,fetchWidth (address b.entry 938) 938,[]⟩]

theorem chooseLostScope (e : Loaded l a) : Scoped .linuxRV a.b (chooseLostLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 938)
    (by change 938 + _ ≤ 1040;have := (fw 938).2;omega) (fw 938).1 noAccess) ?_
  exact .empty


theorem chooseLost (e : Loaded l a) (h : Active l a s 938 i)
    (code : HasWord s 22 sel.word) (count : HasWord s 10 v) :
    ∃ t, Path engine .linuxRV a.b (chooseLostLog a.b) s t ∧
      Active l a t (if sel = .lost then 686 else 942) i ∧
      bytes a t = bytes a s ∧ HasWord t 22 sel.word ∧ HasWord t 10 v := by
  have branch := one_branch e h.atSite (lhs := 22) (rhs := 0) (target := 686) (by decide +kernel)
    (inst938 s (e.controls _ h.atSite.frame).2.2) .eq 7940 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) code rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.eq.holds sel.word 0 = decide (sel = .lost) := by cases sel <;> decide
  rw [chooseLostLog,e.located.entry]
  by_cases yes : sel = .lost
  · simp only [test,decide_eq_true_eq,if_pos yes] at branch ⊢
    exact ⟨_,branch.1.path,h.jumpNext branch.2,rfl,
      jump_keeps code (by decide) (by decide),jump_keeps count (by decide) (by decide)⟩
  · simp only [test,decide_eq_true_eq,if_neg yes] at branch ⊢
    exact ⟨_,branch.1.path,h.skipNext branch.2,rfl,
      skip_keeps code (by decide) (by decide),skip_keeps count (by decide) (by decide)⟩

def chooseFinishLog (b : Buffers) : List Event :=
  [⟨address b.entry 942,fetchWidth (address b.entry 942) 942,[]⟩,
   ⟨address b.entry 944,fetchWidth (address b.entry 944) 944,[]⟩]

theorem chooseFinishScope (e : Loaded l a) : Scoped .linuxRV a.b (chooseFinishLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 942)
    (by change 942 + _ ≤ 1040;have := (fw 942).2;omega) (fw 942).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 944)
    (by change 944 + _ ≤ 1040;have := (fw 944).2;omega) (fw 944).1 noAccess) ?_
  exact .empty


theorem chooseFinish (e : Loaded l a) (h : Active l a s 942 i)
    (code : HasWord s 22 sel.word) (count : HasWord s 10 v) :
    ∃ t, Path engine .linuxRV a.b (chooseFinishLog a.b) s t ∧
      Active l a t (if sel = .finish then 760 else 948) i ∧
      bytes a t = bytes a s ∧ HasWord t 22 sel.word ∧ HasWord t 10 v := by
  obtain ⟨r0,p1⟩ := one_addi e h.atSite (src := 0) (dst := 5) (by decide +kernel)
    (inst942 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep l.actualEntry 942 s 5 1
  change At (a := a) l u 944 at p1
  have h1 : Active l a u 944 i := h.regNext p1 (by decide)
  have one : HasWord u 5 1 := word_set (validReg _ (by decide)) _
  have tag1 : HasWord u 22 sel.word := code.regKeep (by decide)
  have value : HasWord u 10 v := count.regKeep (by decide)
  have branch := one_branch e p1 (lhs := 22) (rhs := 5) (target := 760) (by decide +kernel)
    (inst944 u (e.controls _ p1.frame).2.2) .eq 8008 _ 1
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) tag1 one rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Condition.eq.holds sel.word 1 = decide (sel = .finish) := by cases sel <;> decide
  rw [chooseFinishLog,e.located.entry]
  by_cases yes : sel = .finish
  · simp only [test,decide_eq_true_eq,if_pos yes] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,h1.jumpNext branch.2,rfl,
      jump_keeps tag1 (by decide) (by decide),jump_keeps value (by decide) (by decide)⟩
  · simp only [test,decide_eq_true_eq,if_neg yes] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,h1.skipNext branch.2,rfl,
      skip_keeps tag1 (by decide) (by decide),skip_keeps value (by decide) (by decide)⟩

end Quic.StreamOut.RISCV64
