import Proofs.QuicCertExtsAccumulator
import Proofs.QuicCertExtsRISCV64Begin
noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem slotAt (b : Buffers) (d : Nat) :
    frameBase b + BitVec.ofNat 64 (112+d) = b.slot .linuxRV d := by
  unfold Buffers.slot Buffers.stage
  rw [BitVec.ofNat_add,←BitVec.add_assoc]
  rfl

structure Ready (a : Invocation) (s : RAMMachine) (off cursor n : Nat) : Prop where
  active : Live a s off
  base : HasWord s 9 (a.b.base)
  pos : HasWord s 18 (BitVec.ofNat 64 cursor)
  stop : HasWord s 19 (BitVec.ofNat 64 (a.b.start+a.input.size))
  table : HasWord s 22 (a.b.slot .linuxRV (96+4*n))

def initLog (b : Buffers) : List Event :=
  [⟨b.entry + 42,2,[(.write,b.slot .linuxRV 40,8)]⟩,
   ⟨b.entry + 44,4,[(.write,b.slot .linuxRV 48,8)]⟩,
   ⟨b.entry + 46,2,[(.write,b.slot .linuxRV 56,8)]⟩,
   ⟨b.entry + 48,4,[]⟩,
   ⟨b.entry + 50,4,[]⟩]

theorem initScope (e : Loaded load a) :
    Scoped .linuxRV a.b (initLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 42) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 40,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 48,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 46) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.slot .linuxRV 56,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 50) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem initPath (e : Loaded load a) (c : Begun a s) :
    ∃ t, Runs a (initLog a.b) s t ∧ Ready a t 54 a.b.start 0 ∧
      Accumulator .linuxRV a.b (bytes a t) reject := by
  have h := c.active
  have g := e.geometry
  have b1 := (g.slotInside (off := 40) (n := 8) (by decide) (by decide)).1
  have b2 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).1
  have b3 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).1
  have p0 : At (a := a) load s 42 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have sp0 : HasWord s 2 (frameBase a.b) := h.stack
  have slot0 : frameBase a.b + 152 = (a.b.slot .linuxRV 40) := slotAt _ 40
  have align0 : (a.b.slot .linuxRV 40).toNat % 8 = 0 := by rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have wr0 : canWrite a.b (a.b.slot .linuxRV 40) 8 := ⟨.inr (.inr (.inr rfl)),align0,.inr b1⟩
  obtain ⟨r0,p1⟩ := one_store8 e p0 (by decide) (base := 2) (src := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.start) _ sp0 c.first 152 rfl slot0 wr0 align0
  let u := storeStep load.actualEntry 42 s (a.physical (a.b.slot .linuxRV 40)) 8 ((BitVec.ofNat 64 a.b.start) : Address)
  change At (a := a) load u 44 at p1
  obtain ⟨f1,m1⟩ := store_at e h.frame p1.frame wr0 (off := 42) (w := (BitVec.ofNat 64 a.b.start)) rfl
  have see0 : reg s .x2 = frameBase a.b := by
    have val : s.regs.get? .x2 = some (frameBase a.b) := sp0
    simp [reg,val]
  have sp1 : HasWord u 2 (frameBase a.b) := h.stack.storeKeep
  have slot1 : frameBase a.b + 160 = (a.b.slot .linuxRV 48) := slotAt _ 48
  have align1 : (a.b.slot .linuxRV 48).toNat % 8 = 0 := by rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have wr1 : canWrite a.b (a.b.slot .linuxRV 48) 8 := ⟨.inr (.inr (.inr rfl)),align1,.inr b2⟩
  obtain ⟨r1,p2⟩ := one_store8 e p1 (by decide) (base := 2) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 _ sp1 rfl 160 rfl slot1 wr1 align1
  let v := storeStep load.actualEntry 44 u (a.physical (a.b.slot .linuxRV 48)) 8 (0 : Address)
  change At (a := a) load v 46 at p2
  obtain ⟨f2,m2⟩ := store_at e f1 p2.frame wr1 (off := 44) (w := 0) rfl
  have see1 : reg u .x2 = frameBase a.b := by
    have val : u.regs.get? .x2 = some (frameBase a.b) := sp1
    simp [reg,val]
  have sp2 : HasWord v 2 (frameBase a.b) := h.stack.storeKeep.storeKeep
  have slot2 : frameBase a.b + 168 = (a.b.slot .linuxRV 56) := slotAt _ 56
  have align2 : (a.b.slot .linuxRV 56).toNat % 8 = 0 := by rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have wr2 : canWrite a.b (a.b.slot .linuxRV 56) 8 := ⟨.inr (.inr (.inr rfl)),align2,.inr b3⟩
  obtain ⟨r2,p3⟩ := one_store8 e p2 (by decide) (base := 2) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 _ sp2 rfl 168 rfl slot2 wr2 align2
  let w := storeStep load.actualEntry 46 v (a.physical (a.b.slot .linuxRV 56)) 8 (0 : Address)
  change At (a := a) load w 48 at p3
  obtain ⟨f3,m3⟩ := store_at e f2 p3.frame wr2 (off := 46) (w := 0) rfl
  have see2 : reg v .x2 = frameBase a.b := by
    have val : v.regs.get? .x2 = some (frameBase a.b) := sp2
    simp [reg,val]
  have count : HasWord w 19 (BitVec.ofNat 64 a.input.size) := c.count.storeKeep.storeKeep.storeKeep
  have first : HasWord w 18 (BitVec.ofNat 64 a.b.start) := c.first.storeKeep.storeKeep.storeKeep
  obtain ⟨r3,p4⟩ := one_add e p3 (by decide) (lhs := 19) (rhs := 18) (dst := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ count first rfl
  have eq : BitVec.ofNat 64 a.input.size + BitVec.ofNat 64 a.b.start =
      BitVec.ofNat 64 (a.b.start+a.input.size) := by rw [BitVec.ofNat_add,BitVec.add_comm]
  rw [eq] at r3 p4
  let z := regStep load.actualEntry 48 w 19 (BitVec.ofNat 64 (a.b.start+a.input.size))
  change At (a := a) load z 50 at p4
  have sp4 : HasWord z 2 (frameBase a.b) := h.stack.storeKeep.storeKeep.storeKeep.regKeep (by decide)
  obtain ⟨r4,p5⟩ := one_addi e p4 (by decide) (src := 2) (dst := 22)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 208 rfl
  let t := regStep load.actualEntry 50 z 22 (frameBase a.b + 208)
  change At (a := a) load t 54 at p5
  have run := r0.append (r1.append (r2.append (r3.append r4)))
  simp only [observe,e.width,List.cons_append,List.nil_append,see0,see1,see2,slot0,slot1,slot2] at run
  have memEq : bytes a t = initialArea .linuxRV a.b (bytes a s) := by
    change bytes a w = _
    rw [m3,m2,m1];rfl
  have bank := bank_update e h.bank (areaLocal g _)
  have acc := Accumulator.start g (bytes a s)
  rw [←memEq] at bank acc
  refine ⟨t,?_,⟨⟨?_,f3.mem p5.frame rfl,sp4.regKeep (dst := 22) (by decide),bank,?_⟩,?_,?_,?_,?_⟩,acc⟩
  · unfold initLog
    rw [e.link.current]
    exact run
  · rw [e.link.current];exact p5.pc
  · exact ((h.out.storeKeep.storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((c.base.storeKeep.storeKeep.storeKeep).regKeep (by decide)).regKeep (by decide)
  · exact ((first).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)
  · have slot : frameBase a.b + 208 = a.b.slot .linuxRV (96+4*0) := slotAt _ 96
    rw [←slot]
    exact word_set (validReg _ (by decide)) _

end Quic.CertExts.RISCV64
