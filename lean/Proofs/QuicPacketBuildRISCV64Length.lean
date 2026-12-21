import Proofs.QuicPacketBuildRISCV64LengthSites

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

def lengthLog (b : Buffers) : List Event :=
  [⟨address b.entry 336,fetchWidth (address b.entry 336) 336,[]⟩,
   ⟨address b.entry 340,fetchWidth (address b.entry 340) 340,[(.write,b.packet+56,8)]⟩,
   ⟨address b.entry 344,fetchWidth (address b.entry 344) 344,[]⟩,
   ⟨address b.entry 346,fetchWidth (address b.entry 346) 346,[]⟩]

theorem lengthScope (e : Loaded l a) : Scoped .linuxRV a.b (lengthLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 336)
    (by change 336 + _ ≤ 520;have := (fw 336).2;omega) (fw 336).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 340)
    (by change 340 + _ ≤ 520;have := (fw 340).2;omega) (fw 340).1 (singleAccess
      (x := (.write,a.b.packet+56,8)) (show writes .linuxRV a.b (a.b.packet+56) 8 from .inr (.inl (g.packetWord (i := 56) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by change 344 + _ ≤ 520;have := (fw 344).2;omega) (fw 344).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by change 346 + _ ≤ 520;have := (fw 346).2;omega) (fw 346).1 noAccess) ?_
  exact .empty

theorem lengthPath (e : Loaded l a) {xs : List UInt8} (c : LengthReady l a s xs)
    (fit : a.b.start+(xs.length+2)+4 ≤ 1184) :
    ∃ t, Path engine .linuxRV a.b (lengthLog a.b) s t ∧
      NumberReady l a t xs 2 := by
  have h := c.active
  have g := e.geometry
  have hit := g.packetWord (i := 56) (by decide)
  have wr : writes .linuxRV a.b (a.b.packet+56) 8 := .inr (.inl hit)
  obtain ⟨r0,p1⟩ := one_sub e h.atSite (lhs := 22) (rhs := 20) (dst := 5) (by decide +kernel)
    (inst336 s (e.controls _ h.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ c.dst h.output rfl
  rw [lengthOffset] at r0 p1
  let off := BitVec.ofNat 64 (a.b.start+xs.length)
  let u := regStep l.actualEntry 336 s 5 off
  change At (a := a) l u 340 at p1
  have hu := h.regNext p1 (by decide)
  have val : HasWord u 5 off := word_set (validReg _ (by decide)) _
  have ok : canWrite a.b (a.b.packet+56) 8 :=
    ⟨by decide,g.packetWordAligned (i := 56) (by decide) (by decide),wr⟩
  have loc : reg u .x21 = a.b.packet := by
    have key : u.regs.get? .x21 = some a.b.packet := hu.packet
    simp [reg,key]
  obtain ⟨r1,p2⟩ := one_store8 e p1 (base := 21) (src := 5) (by decide +kernel)
    (inst340 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.packet+56) hu.packet val 56 rfl
    rfl ok ok.2.1
  let v := storeStep l.actualEntry 340 u (a.physical (a.b.packet+56)) 8 (off.setWidth (8*8))
  change At (a := a) l v 344 at p2
  change Runs a [⟨address l.actualEntry 340,fetchWidth (address l.actualEntry 340) 340,
    [(.write,reg u .x21+56,8)]⟩] u v at r1
  rw [loc] at r1
  have hv := hu.storeNext p2
  have mem := slot_store (s := u) (off := 340) (w := off) e ⟨ok,subvalid g.record hit⟩
  have put := c.placed.reserve g fit (u := bytes a v) mem
  have dst : HasWord v 22 (a.b.atByte xs.length) := (c.dst.regKeep (by decide)).storeKeep
  have sp : HasWord v 24 a.b.sprec := (c.sprec.regKeep (by decide)).storeKeep
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 22) (dst := 22) (by decide +kernel)
    (inst344 v (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ dst 2 rfl
  have add : a.b.atByte xs.length + sign_extend (m := 64) (2 : BitVec 12) =
      a.b.atByte (xs.length+2) := skipLength _ _
  rw [add] at r2 p3
  let w := regStep l.actualEntry 344 v 22 (a.b.atByte (xs.length+2))
  change At (a := a) l w 346 at p3
  have hw := hv.regNext p3 (by decide)
  have dest : HasWord w 22 (a.b.atByte (xs.length+2)) := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_jal e p3 (dest := 392) (by decide +kernel)
    (inst346 w (e.controls _ p3.frame).2.1) 46 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [lengthLog,e.located.entry]
  exact ⟨_,(r0.append (r1.append (r2.append r3))).path,hw.jumpNext p4,
    (sp.regKeep (by decide)).jump,put,dest.jump⟩

end Quic.PacketBuild.RISCV64
