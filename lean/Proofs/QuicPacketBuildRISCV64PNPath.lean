import Proofs.QuicPacketBuildRISCV64PNBytes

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

def pnLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[(.read,b.packet+24,8)]⟩,
   ⟨address b.entry 396,fetchWidth (address b.entry 396) 396,[]⟩,
   ⟨address b.entry 400,fetchWidth (address b.entry 400) 400,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[]⟩,
   ⟨address b.entry 408,fetchWidth (address b.entry 408) 408,[(.write,b.atByte (n+1),1)]⟩,
   ⟨address b.entry 412,fetchWidth (address b.entry 412) 412,[]⟩,
   ⟨address b.entry 416,fetchWidth (address b.entry 416) 416,[(.write,b.atByte (n+2),1)]⟩,
   ⟨address b.entry 420,fetchWidth (address b.entry 420) 420,[(.write,b.atByte (n+3),1)]⟩,
   ⟨address b.entry 424,fetchWidth (address b.entry 424) 424,[]⟩,
   ⟨address b.entry 426,fetchWidth (address b.entry 426) 426,[]⟩,
   ⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[(.write,b.packet+8,8)]⟩]

theorem pnScope (e : Loaded l a) (fit : a.b.start+n+4 ≤ 1184) : Scoped .linuxRV a.b (pnLog a.b n) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 520;have := (fw 392).2;omega) (fw 392).1 (singleAccess
      (x := (.read,a.b.packet+24,8)) (show reads .linuxRV a.b (a.b.packet+24) 8 from .inr (.inr (.inl (g.packetWord (i := 24) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by change 396 + _ ≤ 520;have := (fw 396).2;omega) (fw 396).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by change 400 + _ ≤ 520;have := (fw 400).2;omega) (fw 400).1 (singleAccess
      (x := (.write,a.b.atByte n,1)) (g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by change 404 + _ ≤ 520;have := (fw 404).2;omega) (fw 404).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by change 408 + _ ≤ 520;have := (fw 408).2;omega) (fw 408).1 (singleAccess
      (x := (.write,a.b.atByte (n+1),1)) (g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by change 412 + _ ≤ 520;have := (fw 412).2;omega) (fw 412).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by change 416 + _ ≤ 520;have := (fw 416).2;omega) (fw 416).1 (singleAccess
      (x := (.write,a.b.atByte (n+2),1)) (g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by change 420 + _ ≤ 520;have := (fw 420).2;omega) (fw 420).1 (singleAccess
      (x := (.write,a.b.atByte (n+3),1)) (g.atByteWrite (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by change 424 + _ ≤ 520;have := (fw 424).2;omega) (fw 424).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 426)
    (by change 426 + _ ≤ 520;have := (fw 426).2;omega) (fw 426).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 430)
    (by change 430 + _ ≤ 520;have := (fw 430).2;omega) (fw 430).1 (singleAccess
      (x := (.write,a.b.packet+8,8)) (show writes .linuxRV a.b (a.b.packet+8) 8 from .inr (.inl (g.packetWord (i := 8) (by decide)))))) ?_
  exact .empty

structure CompleteHeader (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (xs : List UInt8) (gap : Nat) : Prop where
  active : Active l a t 434 a.b.cursor
  sprec : HasWord t 24 a.b.sprec
  head : HeaderWritten .linuxRV a.b (bytes a a.initial) (bytes a t) (kept a) xs gap
  dst : HasWord t 22 (a.b.atByte (sizeWithPN xs gap))

theorem pnPath (e : Loaded l a) {xs : List UInt8} {gap : Nat} (c : NumberReady l a s xs gap) :
    ∃ t, Path engine .linuxRV a.b (pnLog a.b (xs.length+gap)) s t ∧
      CompleteHeader l a t xs gap := by
  let n := xs.length+gap
  have fit : a.b.start+n+4 ≤ 1184 := c.bytesSet.fit
  have h := c.active
  have g := e.geometry
  have hit : inside a.b.record (a.b.packet+24) 8 := g.packetWord (i := 24) (by decide)
  have valid := subvalid g.record hit
  have wr : writes .linuxRV a.b (a.b.packet+8) 8 := .inr (.inl (g.packetWord (i := 8) (by decide)))
  have num : mappedBytes (mapping a s) (a.b.packet+24) 8 = a.b.number.toBitVec :=
    (mappedWord valid rfl).trans (c.bytesSet.number g)
  obtain ⟨r0,p1⟩ := one_load8 e h.atSite (src := 21) (dst := 5) (by decide +kernel)
    (inst392 s (e.controls _ h.atSite.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.packet 24 rfl (a.b.packet+24) rfl
    ⟨by decide,g.packetWordAligned (i := 24) (by decide) (by decide),.inr (.inr (.inl hit))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [num] at r0 p1
  let u1 := regStep l.actualEntry 392 s 5 a.b.number.toBitVec
  change At (a := a) l u1 396 at p1
  have h1 := h.regNext p1 (by decide)
  have sp1 : HasWord u1 24 a.b.sprec := c.sprec.regKeep (by decide)
  have dst1 : HasWord u1 22 (a.b.atByte n) := c.dst.regKeep (by decide)
  have pn1 : HasWord u1 5 a.b.number.toBitVec := word_set (validReg _ (by decide)) _
  have see : reg s .x21 = a.b.packet := by
    have key : s.regs.get? .x21 = some a.b.packet := h.packet
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 392,fetchWidth (address l.actualEntry 392) 392,
    [(.read,reg s .x21+24,8)]⟩] s u1 at r0
  rw [see] at r0
  obtain ⟨r1,p2⟩ := one_srli e p1 (src := 5) (dst := 6) (by decide +kernel)
    (inst396 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ pn1 24 rfl
  let u2 := regStep l.actualEntry 396 u1 6 (a.b.number.toBitVec >>> 24)
  change At (a := a) l u2 400 at p2
  have h2 := h1.regNext p2 (by decide)
  have sp2 : HasWord u2 24 a.b.sprec := sp1.regKeep (by decide)
  have dst2 : HasWord u2 22 (a.b.atByte n) := dst1.regKeep (by decide)
  have pn2 : HasWord u2 5 a.b.number.toBitVec := pn1.regKeep (by decide)
  have val2 : HasWord u2 6 (a.b.number.toBitVec >>> 24) := word_set (validReg _ (by decide)) _
  have ok2 : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r2,p3⟩ := one_store1 e p2 (src := 6) (base := 22) (by decide +kernel)
    (inst400 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte n) dst2 val2 0 rfl
    (by change a.b.atByte n+0#64 = _;rw [BitVec.add_zero]) ok2 (Nat.mod_one _)
  let u3 := storeStep l.actualEntry 400 u2 (a.physical (a.b.atByte n)) 1 (pnByte a.b.number.toBitVec 24).toBitVec
  change At (a := a) l u3 404 at p3
  have h3 := h2.storeNext p3
  have sp3 : HasWord u3 24 a.b.sprec := sp2.storeKeep
  have dst3 : HasWord u3 22 (a.b.atByte n) := dst2.storeKeep
  have pn3 : HasWord u3 5 a.b.number.toBitVec := pn2.storeKeep
  have put0 := byteStore e u2 400 ok2 (pnByte a.b.number.toBitVec 24)
  have see2 : reg u2 .x22 = a.b.atByte n := by
    have key : u2.regs.get? .x22 = some (a.b.atByte n) := dst2
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 400,fetchWidth (address l.actualEntry 400) 400,
    [(.write,reg u2 .x22,1)]⟩] u2 u3 at r2
  rw [see2] at r2
  obtain ⟨r3,p4⟩ := one_srli e p3 (src := 5) (dst := 6) (by decide +kernel)
    (inst404 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ pn3 16 rfl
  let u4 := regStep l.actualEntry 404 u3 6 (a.b.number.toBitVec >>> 16)
  change At (a := a) l u4 408 at p4
  have h4 := h3.regNext p4 (by decide)
  have sp4 : HasWord u4 24 a.b.sprec := sp3.regKeep (by decide)
  have dst4 : HasWord u4 22 (a.b.atByte n) := dst3.regKeep (by decide)
  have pn4 : HasWord u4 5 a.b.number.toBitVec := pn3.regKeep (by decide)
  have val4 : HasWord u4 6 (a.b.number.toBitVec >>> 16) := word_set (validReg _ (by decide)) _
  have ok4 : canWrite a.b (a.b.atByte (n+1)) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r4,p5⟩ := one_store1 e p4 (src := 6) (base := 22) (by decide +kernel)
    (inst408 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte (n+1)) dst4 val4 1 rfl
    (atByte_add _ _ 1) ok4 (Nat.mod_one _)
  let u5 := storeStep l.actualEntry 408 u4 (a.physical (a.b.atByte (n+1))) 1 (pnByte a.b.number.toBitVec 16).toBitVec
  change At (a := a) l u5 412 at p5
  have h5 := h4.storeNext p5
  have sp5 : HasWord u5 24 a.b.sprec := sp4.storeKeep
  have dst5 : HasWord u5 22 (a.b.atByte n) := dst4.storeKeep
  have pn5 : HasWord u5 5 a.b.number.toBitVec := pn4.storeKeep
  have put1 := byteStore e u4 408 ok4 (pnByte a.b.number.toBitVec 16)
  have see4 : reg u4 .x22 = a.b.atByte n := by
    have key : u4.regs.get? .x22 = some (a.b.atByte n) := dst4
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 408,fetchWidth (address l.actualEntry 408) 408,
    [(.write,reg u4 .x22+1,1)]⟩] u4 u5 at r4
  rw [see4,show a.b.atByte n+1 = a.b.atByte (n+1) from atByte_add _ _ 1] at r4
  obtain ⟨r5,p6⟩ := one_srli e p5 (src := 5) (dst := 6) (by decide +kernel)
    (inst412 u5 (e.controls _ p5.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ pn5 8 rfl
  let u6 := regStep l.actualEntry 412 u5 6 (a.b.number.toBitVec >>> 8)
  change At (a := a) l u6 416 at p6
  have h6 := h5.regNext p6 (by decide)
  have sp6 : HasWord u6 24 a.b.sprec := sp5.regKeep (by decide)
  have dst6 : HasWord u6 22 (a.b.atByte n) := dst5.regKeep (by decide)
  have pn6 : HasWord u6 5 a.b.number.toBitVec := pn5.regKeep (by decide)
  have val6 : HasWord u6 6 (a.b.number.toBitVec >>> 8) := word_set (validReg _ (by decide)) _
  have ok6 : canWrite a.b (a.b.atByte (n+2)) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r6,p7⟩ := one_store1 e p6 (src := 6) (base := 22) (by decide +kernel)
    (inst416 u6 (e.controls _ p6.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte (n+2)) dst6 val6 2 rfl
    (atByte_add _ _ 2) ok6 (Nat.mod_one _)
  let u7 := storeStep l.actualEntry 416 u6 (a.physical (a.b.atByte (n+2))) 1 (pnByte a.b.number.toBitVec 8).toBitVec
  change At (a := a) l u7 420 at p7
  have h7 := h6.storeNext p7
  have sp7 : HasWord u7 24 a.b.sprec := sp6.storeKeep
  have dst7 : HasWord u7 22 (a.b.atByte n) := dst6.storeKeep
  have pn7 : HasWord u7 5 a.b.number.toBitVec := pn6.storeKeep
  have put2 := byteStore e u6 416 ok6 (pnByte a.b.number.toBitVec 8)
  have see6 : reg u6 .x22 = a.b.atByte n := by
    have key : u6.regs.get? .x22 = some (a.b.atByte n) := dst6
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 416,fetchWidth (address l.actualEntry 416) 416,
    [(.write,reg u6 .x22+2,1)]⟩] u6 u7 at r6
  rw [see6,show a.b.atByte n+2 = a.b.atByte (n+2) from atByte_add _ _ 2] at r6
  have ok7 : canWrite a.b (a.b.atByte (n+3)) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite (by omega)⟩
  obtain ⟨r7,p8⟩ := one_store1 e p7 (src := 5) (base := 22) (by decide +kernel)
    (inst420 u7 (e.controls _ p7.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.atByte (n+3)) dst7 pn7 3 rfl
    (atByte_add _ _ 3) ok7 (Nat.mod_one _)
  have last : a.b.number.toBitVec.setWidth (8*1) = (pnByte a.b.number.toBitVec 0).toBitVec := by
    unfold pnByte;rw [BitVec.ushiftRight_zero]
  rw [last] at r7 p8
  let u8 := storeStep l.actualEntry 420 u7 (a.physical (a.b.atByte (n+3))) 1 (pnByte a.b.number.toBitVec 0).toBitVec
  change At (a := a) l u8 424 at p8
  have h8 := h7.storeNext p8
  have sp8 : HasWord u8 24 a.b.sprec := sp7.storeKeep
  have dst8 : HasWord u8 22 (a.b.atByte n) := dst7.storeKeep
  have put3 := byteStore e u7 420 ok7 (pnByte a.b.number.toBitVec 0)
  have see7 : reg u7 .x22 = a.b.atByte n := by
    have key : u7.regs.get? .x22 = some (a.b.atByte n) := dst7
    simp [reg,key]
  change Runs a [⟨address l.actualEntry 420,fetchWidth (address l.actualEntry 420) 420,
    [(.write,reg u7 .x22+3,1)]⟩] u7 u8 at r7
  rw [see7,show a.b.atByte n+3 = a.b.atByte (n+3) from atByte_add _ _ 3] at r7
  have put : Quic.StreamFrame.Registered.Placed (bytes a s) (bytes a u8) (a.b.atByte n) (pnBytes a.b) :=
    placedFour g fit put0 put1 put2 put3
  obtain ⟨r8,p9⟩ := one_addi e p8 (src := 22) (dst := 22) (by decide +kernel)
    (inst424 u8 (e.controls _ p8.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ dst8 4 rfl
  have add : a.b.atByte n + sign_extend (m := 64) (4 : BitVec 12) =
      a.b.atByte (sizeWithPN xs gap) := pnEnd _ _ _
  rw [add] at r8 p9
  let u9 := regStep l.actualEntry 424 u8 22 (a.b.atByte (sizeWithPN xs gap))
  change At (a := a) l u9 426 at p9
  have h9 := h8.regNext p9 (by decide)
  have dst9 : HasWord u9 22 (a.b.atByte (sizeWithPN xs gap)) := word_set (validReg _ (by decide)) _
  obtain ⟨r9,p10⟩ := one_sub e p9 (lhs := 22) (rhs := 19) (dst := 5) (by decide +kernel)
    (inst426 u9 (e.controls _ p9.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ dst9 h9.cursor rfl
  rw [headerOffset] at r9 p10
  let len := BitVec.ofNat 64 (sizeWithPN xs gap)
  let u10 := regStep l.actualEntry 426 u9 5 len
  change At (a := a) l u10 430 at p10
  have h10 := h9.regNext p10 (by decide)
  have val : HasWord u10 5 len := word_set (validReg _ (by decide)) _
  have ok : canWrite a.b (a.b.packet+8) 8 :=
    ⟨by decide,g.packetWordAligned (i := 8) (by decide) (by decide),wr⟩
  have loc : reg u10 .x21 = a.b.packet := by
    have key : u10.regs.get? .x21 = some a.b.packet := h10.packet
    simp [reg,key]
  obtain ⟨r10,p11⟩ := one_store8 e p10 (base := 21) (src := 5) (by decide +kernel)
    (inst430 u10 (e.controls _ p10.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.packet+8) h10.packet val 8 rfl
    rfl ok ok.2.1
  let u11 := storeStep l.actualEntry 430 u10 (a.physical (a.b.packet+8)) 8 (len.setWidth (8*8))
  change At (a := a) l u11 434 at p11
  change Runs a [⟨address l.actualEntry 430,fetchWidth (address l.actualEntry 430) 430,
    [(.write,reg u10 .x21+8,8)]⟩] u10 u11 at r10
  rw [loc] at r10
  have mem := slot_store (s := u10) (off := 430) (w := len) e
    ⟨ok,subvalid g.record (g.packetWord (i := 8) (by decide))⟩
  rw [pnLog,e.located.entry]
  have ptr : HasWord u10 24 a.b.sprec := (sp8.regKeep (by decide)).regKeep (by decide)
  have dest : HasWord u10 22 (a.b.atByte (sizeWithPN xs gap)) := dst9.regKeep (by decide)
  exact ⟨u11,(r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10))))))))))).path,h10.storeNext p11,ptr.storeKeep,
    c.bytesSet.finish g put mem,dest.storeKeep⟩

end Quic.PacketBuild.RISCV64
