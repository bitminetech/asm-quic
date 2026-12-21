import Proofs.QuicPacketBuildToken
import Proofs.QuicPacketBuildRISCV64TokenSites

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

def tokenTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[]⟩,
   ⟨address b.entry 304,fetchWidth (address b.entry 304) 304,[]⟩]

theorem tokenTestScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 520;have := (fw 302).2;omega) (fw 302).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by change 304 + _ ≤ 520;have := (fw 304).2;omega) (fw 304).1 noAccess) ?_
  exact .empty

structure LengthReady (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (xs : List UInt8) : Prop where
  active : Active l a t 336 a.b.cursor
  sprec : HasWord t 24 a.b.sprec
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a t)
    (kept a) xs
  dst : HasWord t 22 (a.b.atByte xs.length)

structure NeedToken (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  active : Active l a t 308 a.b.cursor
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a t) (tokenSlots a)
    (sizedBytes a.b (bytes a a.initial))
  dst : HasWord t 10 (a.b.atByte (sizedPos a.b))
  sprec : HasWord t 24 a.b.sprec
  token : HasWord t 23 (BitVec.ofNat 64 (retryCount a.b))

theorem tokenTest (e : Loaded l a) (c : Sized l a s) :
    ∃ t, Path engine .linuxRV a.b (tokenTestLog a.b) s t ∧
      (if retryCount a.b = 0 then LengthReady l a t (initialBytes a.b (bytes a a.initial))
       else NeedToken l a t) := by
  have h := c.active
  have g := e.geometry
  obtain ⟨r,p⟩ := one_add e h.atSite (lhs := 0) (rhs := 10) (dst := 22) (by decide +kernel)
    (inst302 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl c.dst rfl
  rw [show (0 : Address)+a.b.atByte (sizedPos a.b) = a.b.atByte (sizedPos a.b) by simp] at r p
  let u := regStep l.actualEntry 302 s 22 (a.b.atByte (sizedPos a.b))
  change At (a := a) l u 304 at p
  have hu := h.regNext p (by decide)
  have cnt : HasWord u 23 (BitVec.ofNat 64 (retryCount a.b)) := c.token.regKeep (by decide)
  have dest : HasWord u 22 (a.b.atByte (sizedPos a.b)) := word_set (validReg _ (by decide)) _
  have sp : HasWord u 24 a.b.sprec := c.sprec.regKeep (by decide)
  have cut := one_branch e p (target := 336) (lhs := 23) (rhs := 0) (by decide +kernel)
    (inst304 u (e.controls _ p.frame).2.2) .eq 32 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) cnt rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [tokenTestLog,e.located.entry]
  by_cases z : retryCount a.b = 0
  · simp only [Condition.holds,decide_eq_true_eq,if_pos (e.fields.retryZero.mpr z)] at cut
    simp only [if_pos z,initialEmpty z]
    refine ⟨_,(r.append cut.1).path,hu.jumpNext cut.2,sp.jump,c.placed,?_⟩
    rw [sizedBytes_size]
    exact dest.jump
  · simp only [Condition.holds,decide_eq_true_eq,if_neg (mt e.fields.retryZero.mp z)] at cut
    simp only [if_neg z]
    exact ⟨_,(r.append cut.1).path,hu.skipNext cut.2,c.placed,
      HasWord.skip (c.dst.regKeep (by decide)),sp.skip,cnt.skip⟩

end Quic.PacketBuild.RISCV64
