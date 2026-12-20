import Proofs.QuicFramesOutRISCV64LastSites
import Proofs.QuicFramesOutWord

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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

def final2Log (b : Buffers) : List Event :=
  [⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[]⟩,
   ⟨address b.entry 386,fetchWidth (address b.entry 386) 386,[]⟩]

theorem final2Scope (e : Loaded l a) : Scoped .linuxRV a.b (final2Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 384)
    (by change 384 + _ ≤ 1012;have := (fw 384).2;omega) (fw 384).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 386)
    (by change 386 + _ ≤ 1012;have := (fw 386).2;omega) (fw 386).1 noAccess) ?_
  exact .empty

theorem final2Guard (e : Loaded l a) (h : Active l a s 384 n) :
    ∃ t, Path engine .linuxRV a.b (final2Log a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.space = 2 then 460 else 390) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨lit,p1⟩ := one_addi e h.atSite (src := 0) (dst := 5) (by decide +kernel)
    (inst384 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep l.actualEntry 384 s 5 2
  change At (a := a) l u 386 at p1
  have hu : Active l a u 386 n := h.regNext p1 (by decide)
  have testVal : HasWord u 5 2 := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 18) (rhs := 5) (target := 460) (by decide +kernel)
    (inst386 u (e.controls _ p1.frame).2.2) .eq 74 _ 2 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) hu.space testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,eq] at branch
  rw [final2Log,e.located.entry]
  by_cases take : a.b.space = 2
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

def final1Log (b : Buffers) : List Event :=
  [⟨address b.entry 418,fetchWidth (address b.entry 418) 418,[]⟩,
   ⟨address b.entry 420,fetchWidth (address b.entry 420) 420,[]⟩]

theorem final1Scope (e : Loaded l a) : Scoped .linuxRV a.b (final1Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 418)
    (by change 418 + _ ≤ 1012;have := (fw 418).2;omega) (fw 418).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by change 420 + _ ≤ 1012;have := (fw 420).2;omega) (fw 420).1 noAccess) ?_
  exact .empty

theorem final1Guard (e : Loaded l a) (h : Active l a s 418 n) :
    ∃ t, Path engine .linuxRV a.b (final1Log a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.space = 1 then 460 else 424) n := by
  have eq : BitVec.ofNat 64 a.b.space = 1 ↔ a.b.space = 1 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨lit,p1⟩ := one_addi e h.atSite (src := 0) (dst := 5) (by decide +kernel)
    (inst418 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep l.actualEntry 418 s 5 1
  change At (a := a) l u 420 at p1
  have hu : Active l a u 420 n := h.regNext p1 (by decide)
  have testVal : HasWord u 5 1 := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 18) (rhs := 5) (target := 460) (by decide +kernel)
    (inst420 u (e.controls _ p1.frame).2.2) .eq 40 _ 1 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) hu.space testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,eq] at branch
  rw [final1Log,e.located.entry]
  by_cases take : a.b.space = 1
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
