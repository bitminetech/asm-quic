import Proofs.QuicPacketBuildRecord
import Proofs.QuicPacketBuildRISCV64RecordSites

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

def recordLog (b : Buffers) : List Event :=
  [⟨address b.entry 76,fetchWidth (address b.entry 76) 76,[(.write,b.packet,8)]⟩,
   ⟨address b.entry 80,fetchWidth (address b.entry 80) 80,[]⟩,
   ⟨address b.entry 82,fetchWidth (address b.entry 82) 82,[(.write,b.packet+32,8)]⟩,
   ⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[(.read,b.sprec+8,8)]⟩,
   ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[(.write,b.packet+24,8)]⟩,
   ⟨address b.entry 94,fetchWidth (address b.entry 94) 94,[]⟩]

theorem recordScope (e : Loaded l a) : Scoped .linuxRV a.b (recordLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 76)
    (by change 76 + _ ≤ 520;have := (fw 76).2;omega) (fw 76).1 (singleAccess
      (x := (.write,a.b.packet,8)) (show writes .linuxRV a.b (a.b.packet) 8 from .inr (.inl (g.packetBase))))) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by change 80 + _ ≤ 520;have := (fw 80).2;omega) (fw 80).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 82)
    (by change 82 + _ ≤ 520;have := (fw 82).2;omega) (fw 82).1 (singleAccess
      (x := (.write,a.b.packet+32,8)) (show writes .linuxRV a.b (a.b.packet+32) 8 from .inr (.inl (g.packetID))))) ?_
  refine Scoped.cons (g.observed (d := 86)
    (by change 86 + _ ≤ 520;have := (fw 86).2;omega) (fw 86).1 (singleAccess
      (x := (.read,a.b.sprec+8,8)) (show reads .linuxRV a.b (a.b.sprec+8) 8 from .inl (g.spaceRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 90)
    (by change 90 + _ ≤ 520;have := (fw 90).2;omega) (fw 90).1 (singleAccess
      (x := (.write,a.b.packet+24,8)) (show writes .linuxRV a.b (a.b.packet+24) 8 from .inr (.inl (g.packetWord (i := 24) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 94)
    (by change 94 + _ ≤ 520;have := (fw 94).2;omega) (fw 94).1 noAccess) ?_
  exact .empty

structure Recorded (a : Invocation) (l : Load .linuxRV) (t : RAMMachine) : Prop where
  active : Active l a t 96 a.b.cursor
  bank : Installed .linuxRV a.b (numbered a.b (bytes a a.initial))
    (bytes a t) (kept a)
  sprec : HasWord t 24 a.b.sprec
  two : HasWord t 5 2

theorem record (e : Loaded l a) (c : Cleared a l s) :
    ∃ t, Path engine .linuxRV a.b (recordLog a.b) s t ∧ Recorded a l t := by
  have h := c.active
  have g := e.geometry
  have w0 : writes .linuxRV a.b a.b.packet 8 := .inr (.inl g.packetBase)
  have w32 : writes .linuxRV a.b (a.b.packet+32) 8 := .inr (.inl g.packetID)
  have hit24 : inside a.b.record (a.b.packet+24) 8 := g.packetWord (i := 24) (by decide)
  have w24 : writes .linuxRV a.b (a.b.packet+24) 8 := .inr (.inl hit24)
  have hit : inside a.b.state (a.b.sprec+8) 8 := g.spaceRead (i := 8) (by decide)
  have fit := subvalid g.state hit
  have p0 := h.atSite
  have h0 := h
  have dst : reg s .x21 = a.b.packet := by
    have key : s.regs.get? .x21 = some a.b.packet := h.packet
    simp [reg,key]
  have ok0 : canWrite a.b (a.b.packet) 8 := ⟨by decide,g.aligned _ (by simp),w0⟩
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 21) (src := 19) (by decide +kernel)
    (inst76 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.packet) h0.packet h.cursor 0 rfl
    (by change a.b.packet+0 = _;simp) ok0 ok0.2.1
  let u1 := storeStep l.actualEntry 76 s (a.physical (a.b.packet)) 8 ((BitVec.ofNat 64 a.b.start).setWidth (8*8))
  change At (a := a) l u1 80 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 76,fetchWidth (address l.actualEntry 76) 76,
    [(.write,reg s .x21,8)]⟩] s u1 at r0
  rw [← e.located.entry,dst] at r0
  have h1 := h0.storeNext p1
  have mem1 := slot_store (s := s) (off := 76) (w := (BitVec.ofNat 64 a.b.start)) e ⟨ok0,subvalid g.record g.packetBase⟩
  have b1 := c.bank.packetStore g g.packetBase mem1
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 19) (rhs := 20) (dst := 19) (by decide +kernel)
    (inst80 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ h1.cursor h1.output rfl
  rw [BitVec.add_comm (BitVec.ofNat 64 a.b.start) a.b.output] at mv1 p2
  let u2 := regStep l.actualEntry 80 u1 19 a.b.cursor
  change At (a := a) l u2 82 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 80,fetchWidth (address l.actualEntry 80) 80,
    []⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : Active l a u2 82 a.b.cursor :=
    ⟨p2,h1.sp.regKeep (by decide),h1.arena.regKeep (by decide),h1.packet.regKeep (by decide),
      h1.connection.regKeep (by decide),word_set (validReg _ (by decide)) _,
      h1.output.regKeep (by decide),h1.space.regKeep (by decide)⟩
  have ptr2 : HasWord u2 24 a.b.sprec := c.sprec.storeKeep.regKeep (by decide)
  have ok2 : canWrite a.b (a.b.packet+32) 8 := ⟨by decide,g.packetAligned,w32⟩
  have dstI2 : reg u2 .x21 = a.b.packet := by
    have key : u2.regs.get? .x21 = some a.b.packet := h2.packet
    simp [reg,key]
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 21) (src := 18) (by decide +kernel)
    (inst82 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.packet+32) h2.packet h2.space 32 rfl
    rfl ok2 ok2.2.1
  let u3 := storeStep l.actualEntry 82 u2 (a.physical (a.b.packet+32)) 8 ((BitVec.ofNat 64 a.b.space).setWidth (8*8))
  change At (a := a) l u3 86 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 82,fetchWidth (address l.actualEntry 82) 82,
    [(.write,reg u2 .x21+32,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,dstI2] at r2
  have h3 := h2.storeNext p3
  have mem3 := slot_store (s := u2) (off := 82) (w := (BitVec.ofNat 64 a.b.space)) e ⟨ok2,subvalid g.record g.packetID⟩
  have b3 := b1.packetStore g g.packetID mem3
  have ptr3 : HasWord u3 24 a.b.sprec := ptr2.storeKeep
  have loc : reg u3 .x24 = a.b.sprec := by
    have key : u3.regs.get? .x24 = some a.b.sprec := ptr3
    simp [reg,key]
  have value : mappedBytes (mapping a u3) (a.b.sprec+8) 8 = a.b.number.toBitVec :=
    (mappedWord fit rfl).trans (Installed.number (m := bytes a a.initial) b3 g e.fields (mappedWord fit rfl))
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 24) (dst := 5) (by decide +kernel)
    (inst86 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr3 8 rfl (a.b.sprec+8) rfl
    ⟨by decide,g.numberAligned,.inl hit⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at mv3 p4
  let u4 := regStep l.actualEntry 86 u3 5 a.b.number.toBitVec
  change At (a := a) l u4 90 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 86,fetchWidth (address l.actualEntry 86) 86,
    [(.read,reg u3 .x24+8,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,loc] at r3
  have h4 := h3.regNext p4 (by decide)
  have num : HasWord u4 5 a.b.number.toBitVec := word_set (validReg _ (by decide)) _
  have ptr4 : HasWord u4 24 a.b.sprec := ptr3.regKeep (by decide)
  have ok4 : canWrite a.b (a.b.packet+24) 8 := ⟨by decide,g.packetWordAligned (i := 24) (by decide) (by decide),w24⟩
  have dstI4 : reg u4 .x21 = a.b.packet := by
    have key : u4.regs.get? .x21 = some a.b.packet := h4.packet
    simp [reg,key]
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 21) (src := 5) (by decide +kernel)
    (inst90 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.packet+24) h4.packet num 24 rfl
    rfl ok4 ok4.2.1
  let u5 := storeStep l.actualEntry 90 u4 (a.physical (a.b.packet+24)) 8 (a.b.number.toBitVec.setWidth (8*8))
  change At (a := a) l u5 94 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 90,fetchWidth (address l.actualEntry 90) 90,
    [(.write,reg u4 .x21+24,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,dstI4] at r4
  have h5 := h4.storeNext p5
  have mem5 := slot_store (s := u4) (off := 90) (w := a.b.number.toBitVec) e ⟨ok4,subvalid g.record hit24⟩
  have b5 := b3.packetStore g hit24 mem5
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 0) (dst := 5) (by decide +kernel)
    (inst94 u5 (e.controls _ p5.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u6 := regStep l.actualEntry 94 u5 5 2
  change At (a := a) l u6 96 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 94,fetchWidth (address l.actualEntry 94) 94,
    []⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 := h5.regNext p6 (by decide)
  have ptr5 : HasWord u5 24 a.b.sprec := ptr4.storeKeep
  exact ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨h6,b5,ptr5.regKeep (by decide),word_set (validReg _ (by decide)) _⟩⟩

end Quic.PacketBuild.RISCV64
