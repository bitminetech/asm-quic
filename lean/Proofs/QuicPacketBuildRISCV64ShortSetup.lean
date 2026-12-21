import Proofs.QuicPacketBuildRISCV64Move
import Proofs.QuicPacketBuildRISCV64ShortSites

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

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [xregWrite _ dst writes]
  rfl

open Quic.StreamFrame.Registered (ByteWrite)

def shortSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[(.read,b.connection+1992,8)]⟩,
   ⟨address b.entry 352,fetchWidth (address b.entry 352) 352,[]⟩,
   ⟨address b.entry 354,fetchWidth (address b.entry 354) 354,[]⟩,
   ⟨address b.entry 358,fetchWidth (address b.entry 358) 358,[(.write,b.cursor,1)]⟩,
   ⟨address b.entry 362,fetchWidth (address b.entry 362) 362,[(.read,b.connection+104,8)]⟩,
   ⟨address b.entry 364,fetchWidth (address b.entry 364) 364,[]⟩,
   ⟨address b.entry 368,fetchWidth (address b.entry 368) 368,[]⟩]

theorem shortSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (shortSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 348)
    (by change 348 + _ ≤ 520;have := (fw 348).2;omega) (fw 348).1 (singleAccess
      (x := (.read,a.b.connection+1992,8)) (show reads .linuxRV a.b (a.b.connection+1992) 8 from .inl (g.connectionRead (i := 1992) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 352)
    (by change 352 + _ ≤ 520;have := (fw 352).2;omega) (fw 352).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 354)
    (by change 354 + _ ≤ 520;have := (fw 354).2;omega) (fw 354).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 358)
    (by change 358 + _ ≤ 520;have := (fw 358).2;omega) (fw 358).1 (singleAccess
      (x := (.write,a.b.cursor,1)) (show writes .linuxRV a.b a.b.cursor 1 from .inr (.inr (.inl (g.cursorByte)))))) ?_
  refine Scoped.cons (g.observed (d := 362)
    (by change 362 + _ ≤ 520;have := (fw 362).2;omega) (fw 362).1 (singleAccess
      (x := (.read,a.b.connection+104,8)) (show reads .linuxRV a.b (a.b.connection+104) 8 from .inl (g.connectionRead (i := 104) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by change 364 + _ ≤ 520;have := (fw 364).2;omega) (fw 364).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 368)
    (by change 368 + _ ≤ 520;have := (fw 368).2;omega) (fw 368).1 noAccess) ?_
  exact .empty

theorem shortSetup (e : Loaded l a) (c : HeaderStart a l s 348) :
    ∃ t, Path engine .linuxRV a.b (shortSetupLog a.b) s t ∧
      ReadyMove l a t .short (destMove a.b 1) (kept a) [shortTag a.b] := by
  have g := e.geometry
  have h := c.active
  have init := Prefix.start g c.bank
  have hit : inside a.b.state (a.b.connection+1992) 8 := g.connectionRead (i := 1992) (by decide)
  have fit : (a.b.connection+1992).toNat+8 ≤ 2^64 := subvalid g.state hit
  have hit' : inside a.b.state (a.b.connection+104) 8 := g.connectionRead (i := 104) (by decide)
  have fit' : (a.b.connection+104).toNat+8 ≤ 2^64 := subvalid g.state hit'
  have len := g.start
  have phase : mappedBytes (mapping a s) (a.b.connection+1992) 8 = a.b.keyPhase.toBitVec :=
    (mappedWord fit rfl).trans (init.phase g e.fields (mappedWord fit rfl))
  have h0 := h
  have p0 := h.atSite
  have sp0 := c.sprec
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst348 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h0.connection 1992 rfl (a.b.connection+1992) rfl
    ⟨by decide,g.connectionAligned (i := 1992) (by decide) (by decide),.inl hit⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [phase] at r0 p1
  let u1 := regStep l.actualEntry 348 s 5 a.b.keyPhase.toBitVec
  change At (a := a) l u1 352 at p1
  have h1 := h0.regNext p1 (by decide)
  have sp1 : HasWord u1 24 a.b.sprec := sp0.regKeep (by decide)
  have w1 : HasWord u1 5 a.b.keyPhase.toBitVec := word_set (validReg _ (by decide)) _
  have see0 : reg s .x9 = a.b.connection := by
    have eq : s.regs.get? .x9 = some a.b.connection := h0.connection
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 348,fetchWidth (address l.actualEntry 348) 348,
    [(.read,reg s .x9+1992,8)]⟩] s u1 at r0
  rw [see0] at r0
  obtain ⟨r1,p2⟩ := one_slli e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst352 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) 
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ w1 2 rfl
  let u2 := regStep l.actualEntry 352 u1 5 (a.b.keyPhase.toBitVec <<< 2)
  change At (a := a) l u2 354 at p2
  have h2 := h1.regNext p2 (by decide)
  have sp2 : HasWord u2 24 a.b.sprec := sp1.regKeep (by decide)
  have w2 : HasWord u2 5 (a.b.keyPhase.toBitVec <<< 2) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_ori e p2 (src := 5) (dst := 5) (by decide +kernel)
    (inst354 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) 
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ w2 67 rfl
  let u3 := regStep l.actualEntry 354 u2 5 ((a.b.keyPhase.toBitVec <<< 2) ||| 67)
  change At (a := a) l u3 358 at p3
  have h3 := h2.regNext p3 (by decide)
  have sp3 : HasWord u3 24 a.b.sprec := sp2.regKeep (by decide)
  have w3 : HasWord u3 5 ((a.b.keyPhase.toBitVec <<< 2) ||| 67) := word_set (validReg _ (by decide)) _
  have ok : canWrite a.b a.b.cursor 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inl g.cursorByte))⟩
  have tag : ((a.b.keyPhase.toBitVec <<< 2) ||| (67 : Address)).setWidth (8*1) = (shortTag a.b).toBitVec := by
    unfold shortTag
    rcases g.phaseBit with eq|eq <;> rw [eq] <;> rfl
  obtain ⟨r3,p4⟩ := one_store1 e p3 (src := 5) (base := 19) (by decide +kernel)
    (inst358 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ a.b.cursor h3.cursor w3 0 rfl
    (BitVec.add_zero _) ok (Nat.mod_one _)
  rw [tag] at r3 p4
  let u4 := storeStep l.actualEntry 358 u3 (a.physical a.b.cursor) 1 (shortTag a.b).toBitVec
  change At (a := a) l u4 362 at p4
  have h4 := h3.storeNext p4
  have sp4 : HasWord u4 24 a.b.sprec := sp3.storeKeep
  have see3 : reg u3 .x19 = a.b.cursor := by
    have eq : u3.regs.get? .x19 = some a.b.cursor := h3.cursor
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 358,fetchWidth (address l.actualEntry 358) 358,
    [(.write,reg u3 .x19,1)]⟩] u3 u4 at r3
  rw [see3] at r3
  have put := byteStore e u3 358 ok (shortTag a.b)
  have mem : bytes a u3 = bytes a s := by
    unfold u3 u2 u1
    rw [moveMem,moveMem,moveMem]
  rw [mem] at put
  have wrote : ByteWrite (bytes a s) (bytes a u4) (a.b.atByte 0) (shortTag a.b) := by
    simpa [Buffers.atByte] using put
  have after : Prefix .linuxRV a.b (bytes a a.initial) (bytes a u4) (kept a) [shortTag a.b] :=
    init.byte g wrote rfl (by omega)
  have size' : mappedBytes (mapping a u4) (a.b.connection+104) 8 = BitVec.ofNat 64 a.b.destinationSize :=
    (mappedWord fit' rfl).trans (after.destSize g e.fields (mappedWord fit' rfl))
  obtain ⟨r4,p5⟩ := one_load8 e p4 (src := 9) (dst := 12) (by decide +kernel)
    (inst362 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h4.connection 104 rfl (a.b.connection+104) rfl
    ⟨by decide,g.connectionAligned (i := 104) (by decide) (by decide),.inl hit'⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [size'] at r4 p5
  let u5 := regStep l.actualEntry 362 u4 12 (BitVec.ofNat 64 a.b.destinationSize)
  change At (a := a) l u5 364 at p5
  have h5 := h4.regNext p5 (by decide)
  have sp5 : HasWord u5 24 a.b.sprec := sp4.regKeep (by decide)
  have w5 : HasWord u5 12 (BitVec.ofNat 64 a.b.destinationSize) := word_set (validReg _ (by decide)) _
  have see4 : reg u4 .x9 = a.b.connection := by
    have eq : u4.regs.get? .x9 = some a.b.connection := h4.connection
    simp [reg,eq]
  change Runs a [⟨address l.actualEntry 362,fetchWidth (address l.actualEntry 362) 362,
    [(.read,reg u4 .x9+104,8)]⟩] u4 u5 at r4
  rw [see4] at r4
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 19) (dst := 10) (by decide +kernel)
    (inst364 u5 (e.controls _ p5.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) 
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.cursor 1 rfl
  let u6 := regStep l.actualEntry 364 u5 10 (a.b.cursor+1)
  change At (a := a) l u6 368 at p6
  have h6 := h5.regNext p6 (by decide)
  have sp6 : HasWord u6 24 a.b.sprec := sp5.regKeep (by decide)
  have w6 : HasWord u6 10 (a.b.cursor+1) := word_set (validReg _ (by decide)) _
  obtain ⟨r6,p7⟩ := one_addi e p6 (src := 9) (dst := 11) (by decide +kernel)
    (inst368 u6 (e.controls _ p6.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) 
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.connection 112 rfl
  let u7 := regStep l.actualEntry 368 u6 11 (a.b.connection+112)
  change At (a := a) l u7 372 at p7
  have h7 := h6.regNext p7 (by decide)
  have sp7 : HasWord u7 24 a.b.sprec := sp6.regKeep (by decide)
  have w7 : HasWord u7 11 (a.b.connection+112) := word_set (validReg _ (by decide)) _
  have tailMem : bytes a u7 = bytes a u4 := by
    unfold u7 u6 u5
    rw [moveMem,moveMem,moveMem]
  refine ⟨u7,?_,h7,sp7,?_,w6.regKeep (by decide),w7,(w5.regKeep (by decide)).regKeep (by decide)⟩
  · rw [shortSetupLog,e.located.entry]
    exact (r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r6)))))).path
  · rw [tailMem];exact after

end Quic.PacketBuild.RISCV64
