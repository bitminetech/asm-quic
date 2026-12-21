import Proofs.QuicPacketBuildRISCV64LongSites
import Proofs.QuicPacketBuildFour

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

def fixedLog (b : Buffers) : List Event :=
  [⟨address b.entry 100,fetchWidth (address b.entry 100) 100,[]⟩,
   ⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[]⟩,
   ⟨address b.entry 108,fetchWidth (address b.entry 108) 108,[(.write,b.atByte 0,1)]⟩,
   ⟨address b.entry 112,fetchWidth (address b.entry 112) 112,[(.write,b.atByte 1,1)]⟩,
   ⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[(.write,b.atByte 2,1)]⟩,
   ⟨address b.entry 120,fetchWidth (address b.entry 120) 120,[(.write,b.atByte 3,1)]⟩,
   ⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[]⟩,
   ⟨address b.entry 126,fetchWidth (address b.entry 126) 126,[(.write,b.atByte 4,1)]⟩,
   ⟨address b.entry 130,fetchWidth (address b.entry 130) 130,[(.read,b.connection+104,8)]⟩,
   ⟨address b.entry 132,fetchWidth (address b.entry 132) 132,[(.write,b.atByte 5,1)]⟩,
   ⟨address b.entry 136,fetchWidth (address b.entry 136) 136,[]⟩,
   ⟨address b.entry 140,fetchWidth (address b.entry 140) 140,[]⟩]

theorem fixedScope (e : Loaded l a) : Scoped .linuxRV a.b (fixedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 100)
    (by change 100 + _ ≤ 520;have := (fw 100).2;omega) (fw 100).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by change 104 + _ ≤ 520;have := (fw 104).2;omega) (fw 104).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by change 108 + _ ≤ 520;have := (fw 108).2;omega) (fw 108).1 (singleAccess
      (x := (.write,a.b.atByte 0,1)) (g.atByteWrite (n := 0) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by change 112 + _ ≤ 520;have := (fw 112).2;omega) (fw 112).1 (singleAccess
      (x := (.write,a.b.atByte 1,1)) (g.atByteWrite (n := 1) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by change 116 + _ ≤ 520;have := (fw 116).2;omega) (fw 116).1 (singleAccess
      (x := (.write,a.b.atByte 2,1)) (g.atByteWrite (n := 2) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by change 120 + _ ≤ 520;have := (fw 120).2;omega) (fw 120).1 (singleAccess
      (x := (.write,a.b.atByte 3,1)) (g.atByteWrite (n := 3) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by change 124 + _ ≤ 520;have := (fw 124).2;omega) (fw 124).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 126)
    (by change 126 + _ ≤ 520;have := (fw 126).2;omega) (fw 126).1 (singleAccess
      (x := (.write,a.b.atByte 4,1)) (g.atByteWrite (n := 4) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 130)
    (by change 130 + _ ≤ 520;have := (fw 130).2;omega) (fw 130).1 (singleAccess
      (x := (.read,a.b.connection+104,8)) (show reads .linuxRV a.b (a.b.connection+104) 8 from .inl (g.connectionRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by change 132 + _ ≤ 520;have := (fw 132).2;omega) (fw 132).1 (singleAccess
      (x := (.write,a.b.atByte 5,1)) (g.atByteWrite (n := 5) (by have := g.start;omega)))) ?_
  refine Scoped.cons (g.observed (d := 136)
    (by change 136 + _ ≤ 520;have := (fw 136).2;omega) (fw 136).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by change 140 + _ ≤ 520;have := (fw 140).2;omega) (fw 140).1 noAccess) ?_
  exact .empty

theorem fixedSetup (e : Loaded l a) (c : HeaderStart a l s 100)
    (long : a.b.space ≠ 2) :
    ∃ t, Path engine .linuxRV a.b (fixedLog a.b) s t ∧
      ReadyMove l a t .long (destMove a.b 6) (kept a) (longFixed a.b) := by
  have g := e.geometry
  have h := c.active
  have init := Prefix.start g c.bank
  have hit : inside a.b.state (a.b.connection+104) 8 := g.connectionRead (i := 104) (by decide)
  have fit : (a.b.connection+104).toNat+8 ≤ 2^64 := subvalid g.state hit
  have len := g.start
  have p0 := h.atSite
  have h0 := h
  have sp0 := c.sprec
  obtain ⟨r0,p1⟩ := one_slli e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst100 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.space 5 rfl
  let u1 := regStep l.actualEntry 100 s 5 (BitVec.ofNat 64 a.b.space <<< 5)
  change At (a := a) l u1 104 at p1
  have h1 := h0.regNext p1 (by decide)
  have sp1 : HasWord u1 24 a.b.sprec := sp0.regKeep (by decide)
  have v1 : HasWord u1 5 (BitVec.ofNat 64 a.b.space <<< 5) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_ori e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst104 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v1 195 rfl
  let u2 := regStep l.actualEntry 104 u1 5 ((BitVec.ofNat 64 a.b.space <<< 5) ||| 195)
  change At (a := a) l u2 108 at p2
  have h2 := h1.regNext p2 (by decide)
  have sp2 : HasWord u2 24 a.b.sprec := sp1.regKeep (by decide)
  have v2 : HasWord u2 5 ((BitVec.ofNat 64 a.b.space <<< 5) ||| 195) := word_set (validReg _ (by decide)) _
  have ok3 : canWrite a.b (a.b.atByte 0) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r2,p3⟩ := one_store1 e p2 (src := 5) (base := 19) (by decide +kernel)
    (inst108 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte 0) h2.cursor v2 0 rfl rfl
    ok3 (Nat.mod_one _)
  have tag : ((BitVec.ofNat 64 a.b.space <<< 5) ||| (195 : Address)).setWidth (8*1) = (longTag a.b).toBitVec := by
    unfold longTag
    rcases g.longSpace long with eq|eq <;> rw [eq] <;> decide
  rw [tag] at r2 p3
  let u3 := storeStep l.actualEntry 108 u2 (a.physical (a.b.atByte 0)) 1 (longTag a.b).toBitVec
  change At (a := a) l u3 112 at p3
  have h3 := h2.storeNext p3
  have sp3 : HasWord u3 24 a.b.sprec := sp2.storeKeep
  have put0 := byteStore e u2 108 ok3 (longTag a.b)
  have b0 := init.byte g (u := bytes a u3) put0 rfl (by omega)
  have see2 : reg u2 .x19 = a.b.cursor := by
    have eq : u2.regs.get? .x19 = some a.b.cursor := h2.cursor
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 108,fetchWidth (address l.actualEntry 108) 108,
    [(.write,reg u2 .x19,1)]⟩] u2 u3 at r2
  rw [see2,show a.b.cursor = a.b.atByte 0 by simp [Buffers.atByte]] at r2
  have ok4 : canWrite a.b (a.b.atByte 1) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r3,p4⟩ := one_store1 e p3 (src := 0) (base := 19) (by decide +kernel)
    (inst112 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (a.b.atByte 1) h3.cursor rfl 1 rfl rfl
    ok4 (Nat.mod_one _)
  let u4 := storeStep l.actualEntry 112 u3 (a.physical (a.b.atByte 1)) 1 (0 : UInt8).toBitVec
  change At (a := a) l u4 116 at p4
  have h4 := h3.storeNext p4
  have sp4 : HasWord u4 24 a.b.sprec := sp3.storeKeep
  have put1 := byteStore e u3 112 ok4 (0 : UInt8)
  have b1 := b0.byte g (u := bytes a u4) put1 rfl (by omega)
  have see3 : reg u3 .x19 = a.b.cursor := by
    have eq : u3.regs.get? .x19 = some a.b.cursor := h3.cursor
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 112,fetchWidth (address l.actualEntry 112) 112,
    [(.write,reg u3 .x19+1,1)]⟩] u3 u4 at r3
  rw [see3] at r3
  have ok5 : canWrite a.b (a.b.atByte 2) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r4,p5⟩ := one_store1 e p4 (src := 0) (base := 19) (by decide +kernel)
    (inst116 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (a.b.atByte 2) h4.cursor rfl 2 rfl rfl
    ok5 (Nat.mod_one _)
  let u5 := storeStep l.actualEntry 116 u4 (a.physical (a.b.atByte 2)) 1 (0 : UInt8).toBitVec
  change At (a := a) l u5 120 at p5
  have h5 := h4.storeNext p5
  have sp5 : HasWord u5 24 a.b.sprec := sp4.storeKeep
  have put2 := byteStore e u4 116 ok5 (0 : UInt8)
  have b2 := b1.byte g (u := bytes a u5) put2 rfl (by omega)
  have see4 : reg u4 .x19 = a.b.cursor := by
    have eq : u4.regs.get? .x19 = some a.b.cursor := h4.cursor
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 116,fetchWidth (address l.actualEntry 116) 116,
    [(.write,reg u4 .x19+2,1)]⟩] u4 u5 at r4
  rw [see4] at r4
  have ok6 : canWrite a.b (a.b.atByte 3) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r5,p6⟩ := one_store1 e p5 (src := 0) (base := 19) (by decide +kernel)
    (inst120 u5 (e.controls _ p5.frame).2.2)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 (a.b.atByte 3) h5.cursor rfl 3 rfl rfl
    ok6 (Nat.mod_one _)
  let u6 := storeStep l.actualEntry 120 u5 (a.physical (a.b.atByte 3)) 1 (0 : UInt8).toBitVec
  change At (a := a) l u6 124 at p6
  have h6 := h5.storeNext p6
  have sp6 : HasWord u6 24 a.b.sprec := sp5.storeKeep
  have put3 := byteStore e u5 120 ok6 (0 : UInt8)
  have b3 := b2.byte g (u := bytes a u6) put3 rfl (by omega)
  have see5 : reg u5 .x19 = a.b.cursor := by
    have eq : u5.regs.get? .x19 = some a.b.cursor := h5.cursor
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 120,fetchWidth (address l.actualEntry 120) 120,
    [(.write,reg u5 .x19+3,1)]⟩] u5 u6 at r5
  rw [see5] at r5
  obtain ⟨r6,p7⟩ := one_addi e p6 (src := 0) (dst := 5) (by decide +kernel)
    (inst124 u6 (e.controls _ p6.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u7 := regStep l.actualEntry 124 u6 5 1
  change At (a := a) l u7 126 at p7
  have h7 := h6.regNext p7 (by decide)
  have sp7 : HasWord u7 24 a.b.sprec := sp6.regKeep (by decide)
  have v7 : HasWord u7 5 1 := word_set (validReg _ (by decide)) _
  have ok8 : canWrite a.b (a.b.atByte 4) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r7,p8⟩ := one_store1 e p7 (src := 5) (base := 19) (by decide +kernel)
    (inst126 u7 (e.controls _ p7.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte 4) h7.cursor v7 4 rfl rfl
    ok8 (Nat.mod_one _)
  let u8 := storeStep l.actualEntry 126 u7 (a.physical (a.b.atByte 4)) 1 (1 : UInt8).toBitVec
  change At (a := a) l u8 130 at p8
  have h8 := h7.storeNext p8
  have sp8 : HasWord u8 24 a.b.sprec := sp7.storeKeep
  have put4 := byteStore e u7 126 ok8 (1 : UInt8)
  have b4 := b3.byte g (u := bytes a u8) put4 rfl (by omega)
  have see7 : reg u7 .x19 = a.b.cursor := by
    have eq : u7.regs.get? .x19 = some a.b.cursor := h7.cursor
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 126,fetchWidth (address l.actualEntry 126) 126,
    [(.write,reg u7 .x19+4,1)]⟩] u7 u8 at r7
  rw [see7] at r7
  have size' : mappedBytes (mapping a u8) (a.b.connection+104) 8 = BitVec.ofNat 64 a.b.destinationSize :=
    (mappedWord fit rfl).trans (b4.destSize g e.fields (mappedWord fit rfl))
  obtain ⟨r8,p9⟩ := one_load8 e p8 (src := 9) (dst := 12) (by decide +kernel)
    (inst130 u8 (e.controls _ p8.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h8.connection 104 rfl (a.b.connection+104) rfl
    ⟨by decide,g.connectionAligned (i := 104) (by decide) (by decide),.inl hit⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [size'] at r8 p9
  let u9 := regStep l.actualEntry 130 u8 12 (BitVec.ofNat 64 a.b.destinationSize)
  change At (a := a) l u9 132 at p9
  have h9 := h8.regNext p9 (by decide)
  have sp9 : HasWord u9 24 a.b.sprec := sp8.regKeep (by decide)
  have v9 : HasWord u9 12 (BitVec.ofNat 64 a.b.destinationSize) := word_set (validReg _ (by decide)) _
  have see8 : reg u8 .x9 = a.b.connection := by
    have eq : u8.regs.get? .x9 = some a.b.connection := h8.connection
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 130,fetchWidth (address l.actualEntry 130) 130,
    [(.read,reg u8 .x9+104,8)]⟩] u8 u9 at r8
  rw [see8] at r8
  have ok10 : canWrite a.b (a.b.atByte 5) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r9,p10⟩ := one_store1 e p9 (src := 12) (base := 19) (by decide +kernel)
    (inst132 u9 (e.controls _ p9.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte 5) h9.cursor v9 5 rfl rfl
    ok10 (Nat.mod_one _)
  rw [g.sizeByte] at r9 p10
  let u10 := storeStep l.actualEntry 132 u9 (a.physical (a.b.atByte 5)) 1 (UInt8.ofNat a.b.destinationSize).toBitVec
  change At (a := a) l u10 136 at p10
  have h10 := h9.storeNext p10
  have sp10 : HasWord u10 24 a.b.sprec := sp9.storeKeep
  have put5 := byteStore e u9 132 ok10 (UInt8.ofNat a.b.destinationSize)
  have b5 := b4.byte g (u := bytes a u10) put5 rfl (by omega)
  have see9 : reg u9 .x19 = a.b.cursor := by
    have eq : u9.regs.get? .x19 = some a.b.cursor := h9.cursor
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 132,fetchWidth (address l.actualEntry 132) 132,
    [(.write,reg u9 .x19+5,1)]⟩] u9 u10 at r9
  rw [see9] at r9
  obtain ⟨r10,p11⟩ := one_addi e p10 (src := 19) (dst := 10) (by decide +kernel)
    (inst136 u10 (e.controls _ p10.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h10.cursor 6 rfl
  let u11 := regStep l.actualEntry 136 u10 10 (a.b.cursor+6)
  change At (a := a) l u11 140 at p11
  have h11 := h10.regNext p11 (by decide)
  have sp11 : HasWord u11 24 a.b.sprec := sp10.regKeep (by decide)
  have v11 : HasWord u11 10 (a.b.cursor+6) := word_set (validReg _ (by decide)) _
  obtain ⟨r11,p12⟩ := one_addi e p11 (src := 9) (dst := 11) (by decide +kernel)
    (inst140 u11 (e.controls _ p11.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h11.connection 112 rfl
  let u12 := regStep l.actualEntry 140 u11 11 (a.b.connection+112)
  change At (a := a) l u12 144 at p12
  have h12 := h11.regNext p12 (by decide)
  have sp12 : HasWord u12 24 a.b.sprec := sp11.regKeep (by decide)
  have v12 : HasWord u12 11 (a.b.connection+112) := word_set (validReg _ (by decide)) _
  refine ⟨u12,?_,h12,sp12,b5,v11.regKeep (by decide),v12,
    (v9.storeKeep.regKeep (by decide)).regKeep (by decide)⟩
  rw [fixedLog,e.located.entry]
  exact (r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11)))))))))))).path

end Quic.PacketBuild.RISCV64
