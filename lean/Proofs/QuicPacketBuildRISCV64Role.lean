import Proofs.QuicPacketBuildRISCV64Initial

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

def roleBaseLog (b : Buffers) : List Event :=
  [⟨address b.entry 200,fetchWidth (address b.entry 200) 200,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 204,fetchWidth (address b.entry 204) 204,[(.read,b.connection+336,8)]⟩,
   ⟨address b.entry 208,fetchWidth (address b.entry 208) 208,[]⟩]

theorem roleBaseScope (e : Loaded l a) : Scoped .linuxRV a.b (roleBaseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 200)
    (by change 200 + _ ≤ 520;have := (fw 200).2;omega) (fw 200).1 (singleAccess
      (x := (.read,a.b.connection+16,8)) (show reads .linuxRV a.b (a.b.connection+16) 8 from .inl (g.connectionRead (i := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by change 204 + _ ≤ 520;have := (fw 204).2;omega) (fw 204).1 (singleAccess
      (x := (.read,a.b.connection+336,8)) (show reads .linuxRV a.b (a.b.connection+336) 8 from .inl (g.connectionRead (i := 336) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by change 208 + _ ≤ 520;have := (fw 208).2;omega) (fw 208).1 noAccess) ?_
  exact .empty

def roleExtraLog (b : Buffers) : List Event :=
  [⟨address b.entry 212,fetchWidth (address b.entry 212) 212,[]⟩]

theorem roleExtraScope (e : Loaded l a) : Scoped .linuxRV a.b (roleExtraLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 212)
    (by change 212 + _ ≤ 520;have := (fw 212).2;omega) (fw 212).1 noAccess) ?_
  exact .empty

def roleLog (b : Buffers) :=
  roleBaseLog b ++ if b.client then [] else roleExtraLog b

theorem roleScope (e : Loaded l a) : Scoped .linuxRV a.b (roleLog a.b) := by
  refine (roleBaseScope e).append ?_
  split
  · exact .empty
  · exact roleExtraScope e

theorem roleCost (b : Buffers) : (roleLog b).length ≤ 4 := by
  unfold roleLog
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem rolePath (e : Loaded l a) (c : Positioned l a s 200) :
    ∃ t, Path engine .linuxRV a.b (roleLog a.b) s t ∧
      Positioned l a t 214 ∧
      HasWord t 11 (BitVec.ofNat 64 (retryCount a.b)) := by
  have g := e.geometry
  have h := c.active
  have roleHit : inside a.b.state (a.b.connection+16) 8 := g.connectionRead (i := 16) (by decide)
  have roleFit : (a.b.connection+16).toNat+8 ≤ 2^64 := subvalid g.state roleHit
  have sizeHit : inside a.b.state (a.b.connection+336) 8 := g.connectionRead (i := 336) (by decide)
  have sizeFit : (a.b.connection+336).toNat+8 ≤ 2^64 := subvalid g.state sizeHit
  have h0 := h
  have p0 := h.atSite
  have sp0 := c.sprec
  have dst0 := c.dst
  have roleEq : mappedBytes (mapping a s) (a.b.connection+16) 8 = (if a.b.client then 0 else 1) :=
    (mappedWord roleFit rfl).trans (c.placed.role g e.fields (mappedWord roleFit rfl))
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst200 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h0.connection 16 rfl (a.b.connection+16) rfl
    ⟨by decide,g.connectionAligned (i := 16) (by decide) (by decide),.inl roleHit⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [roleEq] at r0 p1
  let u1 := regStep l.actualEntry 200 s 5 (if a.b.client then 0 else 1)
  change At (a := a) l u1 204 at p1
  have h1 := h0.regNext p1 (by decide)
  have v1 : HasWord u1 5 (if a.b.client then 0 else 1) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 24 a.b.sprec := sp0.regKeep (by decide)
  have dst1 : HasWord u1 22 (longCursor a.b) := dst0.regKeep (by decide)
  have see0 : reg s .x9 = a.b.connection := by
    have eq : s.regs.get? .x9 = some a.b.connection := h0.connection
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 200,fetchWidth (address l.actualEntry 200) 200,
    [(.read,reg s .x9+16,8)]⟩] s u1 at r0
  rw [see0] at r0
  have sizeEq : mappedBytes (mapping a u1) (a.b.connection+336) 8 = (BitVec.ofNat 64 a.b.tokenSize) :=
    (mappedWord sizeFit rfl).trans (c.placed.tokenSize g e.fields (mappedWord sizeFit rfl))
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 9) (dst := 11) (by decide +kernel)
    (inst204 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h1.connection 336 rfl (a.b.connection+336) rfl
    ⟨by decide,g.connectionAligned (i := 336) (by decide) (by decide),.inl sizeHit⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [sizeEq] at r1 p2
  let u2 := regStep l.actualEntry 204 u1 11 (BitVec.ofNat 64 a.b.tokenSize)
  change At (a := a) l u2 208 at p2
  have h2 := h1.regNext p2 (by decide)
  have v2 : HasWord u2 11 (BitVec.ofNat 64 a.b.tokenSize) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 24 a.b.sprec := sp1.regKeep (by decide)
  have dst2 : HasWord u2 22 (longCursor a.b) := dst1.regKeep (by decide)
  have see1 : reg u1 .x9 = a.b.connection := by
    have eq : u1.regs.get? .x9 = some a.b.connection := h1.connection
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 204,fetchWidth (address l.actualEntry 204) 204,
    [(.read,reg u1 .x9+336,8)]⟩] u1 u2 at r1
  rw [see1] at r1
  have left : HasWord u2 5 (if a.b.client then 0 else 1) := v1.regKeep (by decide)
  have cut := one_branch e p2 (lhs := 5) (rhs := 0) (target := 214) (by decide +kernel)
    (inst208 u2 (e.controls _ p2.frame).2.2) .eq 6 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) left rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have flag : Condition.eq.holds (if a.b.client then 0 else 1) 0 = a.b.client := by
    cases a.b.client <;> decide
  simp only [flag] at cut
  cases eq : a.b.client with
  | true =>
    simp only [eq,if_true] at cut
    simp only [roleLog,roleBaseLog,retryCount,eq,if_true,List.append_nil,e.located.entry]
    exact ⟨_,(r0.append (r1.append cut.1)).path,⟨h2.jumpNext cut.2,sp2.jump,c.placed,dst2.jump⟩,v2.jump⟩
  | false =>
    simp only [eq,Bool.false_eq_true,if_false] at cut
    obtain ⟨r2,p3⟩ := cut
    let u3 := skipStep l.actualEntry 208 u2
    change At (a := a) l u3 212 at p3
    have h3 := h2.skipNext p3
    have sp3 : HasWord u3 24 a.b.sprec := sp2.skip
    have dst3 : HasWord u3 22 (longCursor a.b) := dst2.skip
    obtain ⟨r3,p4⟩ := one_addi e p3 (src := 0) (dst := 11) (by decide +kernel)
      (inst212 u3 (e.controls _ p3.frame).2.1)
      (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
    simp only [roleLog,roleBaseLog,roleExtraLog,retryCount,eq,Bool.false_eq_true,if_false,e.located.entry]
    exact ⟨_,(r0.append (r1.append (r2.append r3))).path,
      ⟨h3.regNext p4 (by decide),sp3.regKeep (by decide),c.placed,dst3.regKeep (by decide)⟩,
      word_set (validReg _ (by decide)) _⟩

end Quic.PacketBuild.RISCV64
