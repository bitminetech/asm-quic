import Proofs.QuicPacketBuildRISCV64Dest
import Proofs.QuicPacketBuildSource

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

def sourceSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[]⟩,
   ⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[(.write,b.atByte (6+b.destinationSize),1)]⟩,
   ⟨address b.entry 168,fetchWidth (address b.entry 168) 168,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩,
   ⟨address b.entry 174,fetchWidth (address b.entry 174) 174,[]⟩]

theorem sourceSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (sourceSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 162)
    (by change 162 + _ ≤ 520;have := (fw 162).2;omega) (fw 162).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by change 164 + _ ≤ 520;have := (fw 164).2;omega) (fw 164).1 (singleAccess
      (x := (.write,a.b.atByte (6+a.b.destinationSize),1)) (g.atByteWrite (n := 6+a.b.destinationSize) (by have := g.start;have := g.cid;omega)))) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by change 168 + _ ≤ 520;have := (fw 168).2;omega) (fw 168).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 520;have := (fw 170).2;omega) (fw 170).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 174)
    (by change 174 + _ ≤ 520;have := (fw 174).2;omega) (fw 174).1 noAccess) ?_
  exact .empty

def longCursor (b : Buffers) := b.atByte (15+b.destinationSize)

structure LongHead (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) : Prop where
  active : Active l a s 196 a.b.cursor
  sprec : HasWord s 24 a.b.sprec
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a s) (kept a)
    (longBytes a.b (bytes a a.initial))
  dst : HasWord s 22 (longCursor a.b)

theorem sourceSetup (e : Loaded l a) (c : Destination l a s) :
    ∃ t, Path engine .linuxRV a.b (sourceSetupLog a.b) s t ∧
      ReadyMove l a t .source (sourceMove a.b) (kept a) (longDest a.b (bytes a a.initial) ++ [8]) := by
  have g := e.geometry
  have h := c.active
  have len := g.start
  have lim := g.cid
  have p0 := h.atSite
  have h0 := h
  have sp0 := c.sprec
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst162 s (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u1 := regStep l.actualEntry 162 s 5 8
  change At (a := a) l u1 164 at p1
  have h1 := h0.regNext p1 (by decide)
  have sp1 : HasWord u1 24 a.b.sprec := sp0.regKeep (by decide)
  have v1 : HasWord u1 5 8 := word_set (validReg _ (by decide)) _
  have dst1 : HasWord u1 10 (a.b.atByte (6+a.b.destinationSize)) := c.dst.regKeep (by decide)
  have ok : canWrite a.b (a.b.atByte (6+a.b.destinationSize)) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 10) (src := 5) (by decide +kernel)
    (inst164 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte (6+a.b.destinationSize))
    dst1 v1 0 rfl (BitVec.add_zero _) ok (Nat.mod_one _)
  let u2 := storeStep l.actualEntry 164 u1 (a.physical (a.b.atByte (6+a.b.destinationSize))) 1 8
  change At (a := a) l u2 168 at p2
  have h2 := h1.storeNext p2
  have sp2 : HasWord u2 24 a.b.sprec := sp1.storeKeep
  have dst2 : HasWord u2 10 (a.b.atByte (6+a.b.destinationSize)) := dst1.storeKeep
  have put := byteStore e u1 164 ok 8
  have bank := c.placed.byte g (u := bytes a u2) put (longDestSize _ _).symm (by omega)
  change Runs a [⟨address l.actualEntry 164,fetchWidth (address l.actualEntry 164) 164,
    [(.write,reg u1 .x10,1)]⟩] u1 u2 at r1
  rw [reg10 dst1] at r1
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 10) (dst := 10) (by decide +kernel)
    (inst168 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ dst2 1 rfl
  have loc : a.b.atByte (6+a.b.destinationSize) + sign_extend (m := 64) (1 : BitVec 12) =
      a.b.atByte (7+a.b.destinationSize) := sourceStart a.b
  rw [loc] at r2 p3
  let u3 := regStep l.actualEntry 168 u2 10 (a.b.atByte (7+a.b.destinationSize))
  change At (a := a) l u3 170 at p3
  have h3 := h2.regNext p3 (by decide)
  have sp3 : HasWord u3 24 a.b.sprec := sp2.regKeep (by decide)
  have v3 : HasWord u3 10 (a.b.atByte (7+a.b.destinationSize)) := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 9) (dst := 11) (by decide +kernel)
    (inst170 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3.connection 96 rfl
  let u4 := regStep l.actualEntry 170 u3 11 (a.b.connection+96)
  change At (a := a) l u4 174 at p4
  have h4 := h3.regNext p4 (by decide)
  have sp4 : HasWord u4 24 a.b.sprec := sp3.regKeep (by decide)
  have v4 : HasWord u4 11 (a.b.connection+96) := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 0) (dst := 12) (by decide +kernel)
    (inst174 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u5 := regStep l.actualEntry 174 u4 12 8
  change At (a := a) l u5 176 at p5
  have h5 := h4.regNext p5 (by decide)
  have sp5 : HasWord u5 24 a.b.sprec := sp4.regKeep (by decide)
  have v5 : HasWord u5 12 8 := word_set (validReg _ (by decide)) _
  refine ⟨u5,?_,h5,sp5,bank,(v3.regKeep (by decide)).regKeep (by decide),v4.regKeep (by decide),v5⟩
  rw [sourceSetupLog,e.located.entry]
  exact (r0.append (r1.append (r2.append (r3.append r4)))).path

def sourceLog (b : Buffers) := sourceSetupLog b ++ copyLog .source b (sourceMove b) ++
  [⟨address b.entry 194,fetchWidth (address b.entry 194) 194,[]⟩]

theorem sourceScope (e : Loaded l a) : Scoped .linuxRV a.b (sourceLog a.b) := by
  refine ((sourceSetupScope e).append (copyScope (j := .source) e e.geometry.sourceRoom)).append ?_
  have fw : 0 < fetchWidth (address a.b.entry 194) 194 ∧ fetchWidth (address a.b.entry 194) 194 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  exact Scoped.cons (e.geometry.observed (d := 194) (by change 194+_ ≤ 520;omega) fw.1 noAccess) .empty

theorem sourceCost (b : Buffers) : (sourceLog b).length ≤ 63 := by
  rw [sourceLog,List.length_append,List.length_append,List.length_singleton]
  have := copyCost .source b (sourceMove b)
  have : (sourceSetupLog b).length = 5 := rfl
  have : (sourceMove b).count = 8 := rfl
  omega

theorem sourcePath (e : Loaded l a) (c : Destination l a s) :
    ∃ t, Path engine .linuxRV a.b (sourceLog a.b) s t ∧ LongHead l a t := by
  obtain ⟨u,setup,ready⟩ := sourceSetup e c
  have pos : (sourceMove a.b).pos = (longDest a.b (bytes a a.initial) ++ [8]).length := by
    rw [List.length_append,longDestSize,List.length_singleton]
    change 7+a.b.destinationSize = _
    omega
  obtain ⟨v,copy,h,sprec,put,dst⟩ := copyRun e ready e.geometry.sourceRoom pos
  have endAt : (sourceMove a.b).endAt a.b = longCursor a.b := by
    change a.b.atByte (7+a.b.destinationSize+8) = _
    rw [show 7+a.b.destinationSize+8 = 15+a.b.destinationSize by omega];rfl
  rw [endAt] at dst
  have p := h.atSite
  obtain ⟨r,p1⟩ := one_add e p (lhs := 0) (rhs := 10) (dst := 22) (by decide +kernel)
    (inst194 v (e.controls _ p.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl dst rfl
  rw [show (0 : Address)+longCursor a.b = longCursor a.b by simp] at r p1
  let t := regStep l.actualEntry 194 v 22 (longCursor a.b)
  have run : Path engine .linuxRV a.b
      [⟨address a.b.entry 194,fetchWidth (address a.b.entry 194) 194,[]⟩] v t := by
    rw [e.located.entry];exact r.path
  exact ⟨t,(setup.append copy).append run,h.regNext p1 (by decide),sprec.regKeep (by decide),
    put,word_set (validReg _ (by decide)) _⟩

end Quic.PacketBuild.RISCV64
