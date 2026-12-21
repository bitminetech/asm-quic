import Proofs.QuicPacketBuildRecord
import Proofs.QuicPacketBuildRISCV64FormSites

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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



variable {t : RAMMachine} {d : Address}

def formLog (b : Buffers) : List Event :=
  [⟨address b.entry 96,fetchWidth (address b.entry 96) 96,[]⟩]

theorem formScope (e : Loaded l a) : Scoped .linuxRV a.b (formLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 96)
    (by change 96 + _ ≤ 520;have := (fw 96).2;omega) (fw 96).1 noAccess) ?_
  exact .empty

structure HeaderStart (a : Invocation) (l : Load .linuxRV) (t : RAMMachine) (i : Nat) : Prop where
  active : Active l a t i a.b.cursor
  bank : Installed .linuxRV a.b (numbered a.b (bytes a a.initial))
    (bytes a t) (kept a)
  sprec : HasWord t 24 a.b.sprec

theorem formBranch (e : Loaded l a) (c : Recorded a l s) :
    ∃ t, Path engine .linuxRV a.b (formLog a.b) s t ∧
      HeaderStart a l t (if a.b.space = 2 then 348 else 100) := by
  have h := c.active
  have g := e.geometry
  have eq : (BitVec.ofNat 64 a.b.space = 2) ↔ a.b.space = 2 := by
    have := g.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have branch := one_branch e h.atSite (lhs := 18) (rhs := 5) (target := 348) (by decide +kernel)
    (inst96 s (e.controls _ h.atSite.frame).2.2) .eq 252 _ 2 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) h.space c.two rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (BitVec.ofNat 64 a.b.space) 2 =
      decide (a.b.space = 2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq]
    exact eq
  simp only [test] at branch
  rw [formLog,e.located.entry]
  by_cases take : a.b.space = 2
  · simp [take] at branch ⊢
    exact ⟨_,branch.1.path,h.jumpNext branch.2,c.bank,jump_keeps c.sprec (by decide) (by decide)⟩
  · simp [take] at branch ⊢
    exact ⟨_,branch.1.path,h.skipNext branch.2,c.bank,skip_keeps c.sprec (by decide) (by decide)⟩

end Quic.PacketBuild.RISCV64
