import Proofs.QuicAppFramesRISCV64LookupSites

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
set_option maxHeartbeats 1300000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}

def testIndexLog (b : Buffers) : List Event :=
  [⟨address b.entry 640,fetchWidth (address b.entry 640) 640,[]⟩,
   ⟨address b.entry 642,fetchWidth (address b.entry 642) 642,[]⟩]

theorem testIndexScope (e : Loaded l a) : Scoped .linuxRV a.b (testIndexLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 640)
    (by change 640 + _ ≤ 774;have := (fw 640).2;omega) (fw 640).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 642)
    (by change 642 + _ ≤ 774;have := (fw 642).2;omega) (fw 642).1 noAccess) ?_
  exact .empty

theorem testIndex (e : Loaded l a) (h : Active l a s 640 n) {index : Address}
    (val1 : HasWord s 22 index) :
    ∃ t, Path engine .linuxRV a.b (testIndexLog a.b) s t ∧ t.mem = s.mem ∧ HasWord t 22 index ∧
      Active l a t (if index = 0xffffffffffffffff then 732 else 646) n := by
  have p1 := h.atSite
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
    (inst640 s (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0xffffffffffffffff rfl
  let u2 := regStep l.actualEntry 640 s 5 0xffffffffffffffff
  change At (a := a) l u2 642 at p2
  have a2 : Active l a u2 642 n := h.regNext p2 (by decide)
  have seqAt : HasWord u2 22 index := val1.regKeep (by decide)
  have val2 : HasWord u2 5 0xffffffffffffffff := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 22) (rhs := 5) (target := 732) (by decide +kernel)
    (inst642 u2 (e.controls _ p2.frame).2.2) .eq 90 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) seqAt val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head := r1.path
  have test : Condition.eq.holds index 0xffffffffffffffff =
      decide (index = 0xffffffffffffffff) := by rfl
  simp only [test] at branch
  rw [testIndexLog,e.located.entry]
  by_cases take : index = 0xffffffffffffffff
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,jump_keeps seqAt (by decide) (by decide),a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,skip_keeps seqAt (by decide) (by decide),a2.skipNext branch.2⟩

end Quic.AppFrames.RISCV64
