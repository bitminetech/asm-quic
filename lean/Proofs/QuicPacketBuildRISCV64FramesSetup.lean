import Proofs.QuicPacketBuildFrameSlots
import Proofs.QuicPacketBuildRISCV64FramesSites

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

def framesSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 434,fetchWidth (address b.entry 434) 434,[]⟩,
   ⟨address b.entry 436,fetchWidth (address b.entry 436) 436,[]⟩,
   ⟨address b.entry 440,fetchWidth (address b.entry 440) 440,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 442,fetchWidth (address b.entry 442) 442,[]⟩,
   ⟨address b.entry 446,fetchWidth (address b.entry 446) 446,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[]⟩,
   ⟨address b.entry 452,fetchWidth (address b.entry 452) 452,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 454,fetchWidth (address b.entry 454) 454,[]⟩,
   ⟨address b.entry 456,fetchWidth (address b.entry 456) 456,[]⟩,
   ⟨address b.entry 458,fetchWidth (address b.entry 458) 458,[]⟩,
   ⟨address b.entry 460,fetchWidth (address b.entry 460) 460,[]⟩]

theorem framesSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (framesSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 434)
    (by change 434 + _ ≤ 520;have := (fw 434).2;omega) (fw 434).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by change 436 + _ ≤ 520;have := (fw 436).2;omega) (fw 436).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by change 440 + _ ≤ 520;have := (fw 440).2;omega) (fw 440).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 442)
    (by change 442 + _ ≤ 520;have := (fw 442).2;omega) (fw 442).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 446)
    (by change 446 + _ ≤ 520;have := (fw 446).2;omega) (fw 446).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (g.cellWrite (i := 120) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by change 448 + _ ≤ 520;have := (fw 448).2;omega) (fw 448).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by change 452 + _ ≤ 520;have := (fw 452).2;omega) (fw 452).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (g.cellWrite (i := 128) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 454)
    (by change 454 + _ ≤ 520;have := (fw 454).2;omega) (fw 454).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 456)
    (by change 456 + _ ≤ 520;have := (fw 456).2;omega) (fw 456).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 458)
    (by change 458 + _ ≤ 520;have := (fw 458).2;omega) (fw 458).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by change 460 + _ ≤ 520;have := (fw 460).2;omega) (fw 460).1 noAccess) ?_
  exact .empty

structure BeforeFrames (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (xs : List UInt8) (gap : Nat) : Prop where
  active : Active l a t 462 a.b.cursor
  sprec : HasWord t 24 a.b.sprec
  head : HeaderWritten .linuxRV a.b (bytes a a.initial) (bytes a t)
    (frameSlots .linuxRV a.b (frameStart a.b xs gap) (kept a)) xs gap
  arena : HasWord t 10 a.b.arena
  request : HasWord t 11 (scratchAt .linuxRV a.b 0)
  packet : HasWord t 12 a.b.packet
  output : HasWord t 13 a.b.output
  report : HasWord t 14 (scratchAt .linuxRV a.b 24)

theorem framesSetup (e : Loaded l a) {xs : List UInt8} {gap : Nat} (c : CompleteHeader l a s xs gap) :
    ∃ t, Path engine .linuxRV a.b (framesSetupLog a.b) s t ∧
      BeforeFrames l a t xs gap := by
  have g := e.geometry
  have h := c.active
  obtain ⟨v,w,lead,pn,bank⟩ := c.head.data
  have h0 := h
  have p0 := h.atSite
  have sp0 := c.sprec
  have dest0 := c.dst
  obtain ⟨r0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 20) (dst := 13) (by decide +kernel)
    (inst434 s (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h0.output rfl
  rw [show 0+a.b.output = a.b.output from by simp] at r0 p1
  let u1 := regStep l.actualEntry 434 s 13 a.b.output
  have out1 : HasWord u1 13 a.b.output := word_set (validReg _ (by decide)) _
  change At (a := a) l u1 436 at p1
  have h1 := h0.regNext p1 (by decide)
  have sp1 : HasWord u1 24 a.b.sprec := sp0.regKeep (by decide)
  have dest1 : HasWord u1 22 (a.b.atByte (sizeWithPN xs gap)) := dest0.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_sub e p1 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst436 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1.connection h1.arena rfl
  rw [show a.b.connection-a.b.arena = (BitVec.ofNat 64 a.b.connOffset) from connDelta a.b] at r1 p2
  let u2 := regStep l.actualEntry 436 u1 5 (BitVec.ofNat 64 a.b.connOffset)
  have arg2 : HasWord u2 5 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  change At (a := a) l u2 440 at p2
  have h2 := h1.regNext p2 (by decide)
  have sp2 : HasWord u2 24 a.b.sprec := sp1.regKeep (by decide)
  have dest2 : HasWord u2 22 (a.b.atByte (sizeWithPN xs gap)) := dest1.regKeep (by decide)
  have out2 : HasWord u2 13 a.b.output := out1.regKeep (by decide)
  have slot2 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨r2,p3⟩ := one_store8 e p2 (base := 2) (src := 5) (by decide +kernel)
    (inst440 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) h2.sp arg2 112 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 440 u2 (a.physical (cell .linuxRV a.b 112)) 8 ((BitVec.ofNat 64 a.b.connOffset).setWidth (8*8))
  have mem2 := slot_store (off := 440) (w := (BitVec.ofNat 64 a.b.connOffset)) (s := u2) e slot2
  have bank2 := bank.push (i := 112) g (by decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem2
  change Runs a [⟨address l.actualEntry 440,fetchWidth (address l.actualEntry 440) 440,
    [(.write,reg u2 .x2+112,8)]⟩] u2 u3 at r2
  rw [reg2 h2.sp] at r2
  change At (a := a) l u3 442 at p3
  have h3 := h2.storeNext p3
  have sp3 : HasWord u3 24 a.b.sprec := sp2.storeKeep
  have dest3 : HasWord u3 22 (a.b.atByte (sizeWithPN xs gap)) := dest2.storeKeep
  have out3 : HasWord u3 13 a.b.output := out2.storeKeep
  obtain ⟨r3,p4⟩ := one_sub e p3 (lhs := 24) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst442 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ sp3 h3.arena rfl
  rw [show a.b.sprec-a.b.arena = (BitVec.ofNat 64 a.b.spaceOffset) from spaceDelta a.b] at r3 p4
  let u4 := regStep l.actualEntry 442 u3 5 (BitVec.ofNat 64 a.b.spaceOffset)
  have arg4 : HasWord u4 5 (BitVec.ofNat 64 a.b.spaceOffset) := word_set (validReg _ (by decide)) _
  change At (a := a) l u4 446 at p4
  have h4 := h3.regNext p4 (by decide)
  have sp4 : HasWord u4 24 a.b.sprec := sp3.regKeep (by decide)
  have dest4 : HasWord u4 22 (a.b.atByte (sizeWithPN xs gap)) := dest3.regKeep (by decide)
  have out4 : HasWord u4 13 a.b.output := out3.regKeep (by decide)
  have slot4 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨r4,p5⟩ := one_store8 e p4 (base := 2) (src := 5) (by decide +kernel)
    (inst446 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 120) h4.sp arg4 120 rfl rfl slot4.1 slot4.1.2.1
  let u5 := storeStep l.actualEntry 446 u4 (a.physical (cell .linuxRV a.b 120)) 8 ((BitVec.ofNat 64 a.b.spaceOffset).setWidth (8*8))
  have mem4 := slot_store (off := 446) (w := (BitVec.ofNat 64 a.b.spaceOffset)) (s := u4) e slot4
  have bank4 := bank2.push (i := 120) g (by decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem4
  change Runs a [⟨address l.actualEntry 446,fetchWidth (address l.actualEntry 446) 446,
    [(.write,reg u4 .x2+120,8)]⟩] u4 u5 at r4
  rw [reg2 h4.sp] at r4
  change At (a := a) l u5 448 at p5
  have h5 := h4.storeNext p5
  have sp5 : HasWord u5 24 a.b.sprec := sp4.storeKeep
  have dest5 : HasWord u5 22 (a.b.atByte (sizeWithPN xs gap)) := dest4.storeKeep
  have out5 : HasWord u5 13 a.b.output := out4.storeKeep
  obtain ⟨r5,p6⟩ := one_sub e p5 (lhs := 22) (rhs := 13) (dst := 5) (by decide +kernel)
    (inst448 u5 (e.controls _ p5.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ dest5 out5 rfl
  rw [show a.b.atByte (sizeWithPN xs gap)-a.b.output = (BitVec.ofNat 64 (frameStart a.b xs gap)) from lengthOffset _ _] at r5 p6
  let u6 := regStep l.actualEntry 448 u5 5 (BitVec.ofNat 64 (frameStart a.b xs gap))
  have arg6 : HasWord u6 5 (BitVec.ofNat 64 (frameStart a.b xs gap)) := word_set (validReg _ (by decide)) _
  change At (a := a) l u6 452 at p6
  have h6 := h5.regNext p6 (by decide)
  have sp6 : HasWord u6 24 a.b.sprec := sp5.regKeep (by decide)
  have out6 : HasWord u6 13 a.b.output := out5.regKeep (by decide)
  have slot6 := wordSlot g (d := 128) (by decide) (by decide)
  obtain ⟨r6,p7⟩ := one_store8 e p6 (base := 2) (src := 5) (by decide +kernel)
    (inst452 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 128) h6.sp arg6 128 rfl rfl slot6.1 slot6.1.2.1
  let u7 := storeStep l.actualEntry 452 u6 (a.physical (cell .linuxRV a.b 128)) 8 ((BitVec.ofNat 64 (frameStart a.b xs gap)).setWidth (8*8))
  have mem6 := slot_store (off := 452) (w := (BitVec.ofNat 64 (frameStart a.b xs gap))) (s := u6) e slot6
  have bank6 := bank4.push (i := 128) g (by decide) (by decide)
    (by simp [kept,dataSlots,saved]) mem6
  change Runs a [⟨address l.actualEntry 452,fetchWidth (address l.actualEntry 452) 452,
    [(.write,reg u6 .x2+128,8)]⟩] u6 u7 at r6
  rw [reg2 h6.sp] at r6
  change At (a := a) l u7 454 at p7
  have h7 := h6.storeNext p7
  have sp7 : HasWord u7 24 a.b.sprec := sp6.storeKeep
  have out7 : HasWord u7 13 a.b.output := out6.storeKeep
  obtain ⟨r7,p8⟩ := one_add e p7 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst454 u7 (e.controls _ p7.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h7.arena rfl
  rw [show 0+a.b.arena = a.b.arena from by simp] at r7 p8
  let u8 := regStep l.actualEntry 454 u7 10 a.b.arena
  have base8 : HasWord u8 10 a.b.arena := word_set (validReg _ (by decide)) _
  change At (a := a) l u8 456 at p8
  have h8 := h7.regNext p8 (by decide)
  have sp8 : HasWord u8 24 a.b.sprec := sp7.regKeep (by decide)
  have out8 : HasWord u8 13 a.b.output := out7.regKeep (by decide)
  obtain ⟨r8,p9⟩ := one_addi e p8 (src := 2) (dst := 11) (by decide +kernel)
    (inst456 u8 (e.controls _ p8.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h8.sp 112 rfl
  let u9 := regStep l.actualEntry 456 u8 11 (cell .linuxRV a.b 112)
  have req9 : HasWord u9 11 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  change At (a := a) l u9 458 at p9
  have h9 := h8.regNext p9 (by decide)
  have sp9 : HasWord u9 24 a.b.sprec := sp8.regKeep (by decide)
  have out9 : HasWord u9 13 a.b.output := out8.regKeep (by decide)
  have base9 : HasWord u9 10 a.b.arena := base8.regKeep (by decide)
  obtain ⟨r9,p10⟩ := one_add e p9 (lhs := 0) (rhs := 21) (dst := 12) (by decide +kernel)
    (inst458 u9 (e.controls _ p9.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h9.packet rfl
  rw [show 0+a.b.packet = a.b.packet from by simp] at r9 p10
  let u10 := regStep l.actualEntry 458 u9 12 a.b.packet
  have pkt10 : HasWord u10 12 a.b.packet := word_set (validReg _ (by decide)) _
  change At (a := a) l u10 460 at p10
  have h10 := h9.regNext p10 (by decide)
  have sp10 : HasWord u10 24 a.b.sprec := sp9.regKeep (by decide)
  have out10 : HasWord u10 13 a.b.output := out9.regKeep (by decide)
  have base10 : HasWord u10 10 a.b.arena := base9.regKeep (by decide)
  have req10 : HasWord u10 11 (cell .linuxRV a.b 112) := req9.regKeep (by decide)
  obtain ⟨r10,p11⟩ := one_addi e p10 (src := 2) (dst := 14) (by decide +kernel)
    (inst460 u10 (e.controls _ p10.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h10.sp 136 rfl
  let u11 := regStep l.actualEntry 460 u10 14 (cell .linuxRV a.b 136)
  have cnt11 : HasWord u11 14 (cell .linuxRV a.b 136) := word_set (validReg _ (by decide)) _
  change At (a := a) l u11 462 at p11
  have h11 := h10.regNext p11 (by decide)
  have sp11 : HasWord u11 24 a.b.sprec := sp10.regKeep (by decide)
  have out11 : HasWord u11 13 a.b.output := out10.regKeep (by decide)
  have base11 : HasWord u11 10 a.b.arena := base10.regKeep (by decide)
  have req11 : HasWord u11 11 (cell .linuxRV a.b 112) := req10.regKeep (by decide)
  have pkt11 : HasWord u11 12 a.b.packet := pkt10.regKeep (by decide)
  rw [framesSetupLog,e.located.entry]
  exact ⟨u11,(r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10))))))))))).path,h11,sp11,⟨c.head.fit,v,w,lead,pn,bank6⟩,base11,req11,pkt11,out11,cnt11⟩

end Quic.PacketBuild.RISCV64
