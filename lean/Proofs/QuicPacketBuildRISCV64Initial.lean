import Proofs.QuicPacketBuildRISCV64Below
import Proofs.QuicPacketBuildRetry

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

structure Positioned (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (pc : Nat) : Prop where
  active : Active l a s pc a.b.cursor
  sprec : HasWord s 24 a.b.sprec
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a s) (kept a)
    (longBytes a.b (bytes a a.initial))
  dst : HasWord s 22 (longCursor a.b)

def initialLog (b : Buffers) : List Event :=
  [⟨address b.entry 196,fetchWidth (address b.entry 196) 196,[]⟩]

theorem initialScope (e : Loaded l a) : Scoped .linuxRV a.b (initialLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 196)
    (by change 196 + _ ≤ 520;have := (fw 196).2;omega) (fw 196).1 noAccess) ?_
  exact .empty

theorem initialBranch (e : Loaded l a) (c : LongHead l a s) :
    ∃ t, Path engine .linuxRV a.b (initialLog a.b) s t ∧
      Positioned l a t (if a.b.space = 0 then 200 else 336) := by
  have h := c.active
  have g := e.geometry
  have cut := one_branch e h.atSite (target := 336) (lhs := 18) (rhs := 0) (by decide +kernel)
    (inst196 s (e.controls _ h.atSite.frame).2.2) .ne 140 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.space rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [initialLog,e.located.entry]
  by_cases init : a.b.space = 0
  · simp only [Condition.holds,decide_eq_true_eq,ne_eq,g.spaceZero,init,not_true_eq_false,if_false] at cut
    rw [if_pos init]
    exact ⟨_,cut.1.path,h.skipNext cut.2,c.sprec.skip,c.placed,c.dst.skip⟩
  · simp only [Condition.holds,decide_eq_true_eq,if_pos (mt g.spaceZero.mp init)] at cut
    rw [if_neg init]
    exact ⟨_,cut.1.path,h.jumpNext cut.2,c.sprec.jump,c.placed,c.dst.jump⟩

end Quic.PacketBuild.RISCV64
