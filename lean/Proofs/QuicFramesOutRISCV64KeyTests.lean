import Proofs.QuicFramesOutRISCV64ReadKeys

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat} {flags : Address}

def appAvailLog (b : Buffers) : List Event :=
  [⟨address b.entry 410,fetchWidth (address b.entry 410) 410,[]⟩,
   ⟨address b.entry 414,fetchWidth (address b.entry 414) 414,[]⟩]

theorem appAvailScope (e : Loaded l a) : Scoped .linuxRV a.b (appAvailLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 410)
    (by change 410 + _ ≤ 1012;have := (fw 410).2;omega) (fw 410).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 414)
    (by change 414 + _ ≤ 1012;have := (fw 414).2;omega) (fw 414).1 noAccess) ?_
  exact .empty

theorem appAvail (e : Loaded l a) (h : Active l a s 410 n)
    (data : HasWord s 5 flags) :
    ∃ t, Path engine .linuxRV a.b (appAvailLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 2 ≠ 0 then 970 else 418) n := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_andi e p0 (src := 5) (dst := 5) (by decide +kernel)
    (inst410 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ data 2 rfl
  let u := regStep l.actualEntry 410 s 5 (flags &&& 2)
  change At (a := a) l u 414 at p1
  have hu : Active l a u 414 n := h.regNext p1 (by decide)
  have val : HasWord u 5 (flags &&& 2) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 5) (rhs := 0) (target := 970) (by decide +kernel)
    (inst414 u (e.controls _ p1.frame).2.2) .ne 556 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.ne.holds (flags &&& 2) 0 =
      decide (flags &&& 2 ≠ 0) := by rfl
  simp only [test] at branch
  rw [appAvailLog,e.located.entry]
  by_cases take : flags &&& 2 ≠ 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

def hsAvailLog (b : Buffers) : List Event :=
  [⟨address b.entry 444,fetchWidth (address b.entry 444) 444,[]⟩,
   ⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[]⟩]

theorem hsAvailScope (e : Loaded l a) : Scoped .linuxRV a.b (hsAvailLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 444)
    (by change 444 + _ ≤ 1012;have := (fw 444).2;omega) (fw 444).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by change 448 + _ ≤ 1012;have := (fw 448).2;omega) (fw 448).1 noAccess) ?_
  exact .empty

theorem hsAvail (e : Loaded l a) (h : Active l a s 444 n)
    (data : HasWord s 5 flags) :
    ∃ t, Path engine .linuxRV a.b (hsAvailLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 2 = 0 then 460 else 452) n ∧ HasWord t 5 flags := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_andi e p0 (src := 5) (dst := 6) (by decide +kernel)
    (inst444 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ data 2 rfl
  let u := regStep l.actualEntry 444 s 6 (flags &&& 2)
  change At (a := a) l u 448 at p1
  have hu : Active l a u 448 n := h.regNext p1 (by decide)
  have val : HasWord u 6 (flags &&& 2) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 6) (rhs := 0) (target := 460) (by decide +kernel)
    (inst448 u (e.controls _ p1.frame).2.2) .eq 12 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (flags &&& 2) 0 =
      decide (flags &&& 2 = 0) := by rfl
  simp only [test] at branch
  rw [hsAvailLog,e.located.entry]
  have saved : HasWord u 5 flags := data.regKeep (by decide)
  by_cases take : flags &&& 2 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,hu.jumpNext branch.2,saved.jump⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,hu.skipNext branch.2,skip_keeps saved (by decide) (by decide)⟩

def hsDiscardLog (b : Buffers) : List Event :=
  [⟨address b.entry 452,fetchWidth (address b.entry 452) 452,[]⟩,
   ⟨address b.entry 456,fetchWidth (address b.entry 456) 456,[]⟩]

theorem hsDiscardScope (e : Loaded l a) : Scoped .linuxRV a.b (hsDiscardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 452)
    (by change 452 + _ ≤ 1012;have := (fw 452).2;omega) (fw 452).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by change 456 + _ ≤ 1012;have := (fw 456).2;omega) (fw 456).1 noAccess) ?_
  exact .empty

theorem hsDiscard (e : Loaded l a) (h : Active l a s 452 n)
    (data : HasWord s 5 flags) :
    ∃ t, Path engine .linuxRV a.b (hsDiscardLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 4 = 0 then 970 else 460) n := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_andi e p0 (src := 5) (dst := 6) (by decide +kernel)
    (inst452 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ data 4 rfl
  let u := regStep l.actualEntry 452 s 6 (flags &&& 4)
  change At (a := a) l u 456 at p1
  have hu : Active l a u 456 n := h.regNext p1 (by decide)
  have val : HasWord u 6 (flags &&& 4) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 6) (rhs := 0) (target := 970) (by decide +kernel)
    (inst456 u (e.controls _ p1.frame).2.2) .eq 514 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (flags &&& 4) 0 =
      decide (flags &&& 4 = 0) := by rfl
  simp only [test] at branch
  rw [hsDiscardLog,e.located.entry]
  by_cases take : flags &&& 4 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,r0.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
