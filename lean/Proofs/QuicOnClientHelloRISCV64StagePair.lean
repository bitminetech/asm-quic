import Proofs.QuicOnClientHelloPair
import Proofs.QuicOnClientHelloRISCV64WordScope

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.TPWrite.Registered (ByteWrite)

theorem reg10 {v : Address} (h : HasWord s 10 v) : reg s .x10 = v := by
  change s.regs.get? .x10 = some v at h
  simp [reg,h]

private theorem events (e : Loaded l a) (k : Field) {cur : Address} (u1 u2 u3 u4 u5 : RAMMachine)
    (sp : HasWord s 2 (a.b.fp .linuxRV)) (sp2 : HasWord u2 2 (a.b.fp .linuxRV))
    (sp4 : HasWord u4 2 (a.b.fp .linuxRV)) (sp5 : HasWord u5 2 (a.b.fp .linuxRV))
    (start1 : HasWord u1 10 cur) (start3 : HasWord u3 10 cur) :
      [observe (address l.actualEntry (wordOffset k)) (wordOffset k) s,
       observe (address l.actualEntry (wordOffset k+2)) (wordOffset k+2) u1,
       observe (address l.actualEntry (wordOffset k+6)) (wordOffset k+6) u2,
       observe (address l.actualEntry (wordOffset k+10)) (wordOffset k+10) u3,
       observe (address l.actualEntry (wordOffset k+14)) (wordOffset k+14) u4,
       observe (address l.actualEntry (wordOffset k+18)) (wordOffset k+18) u5] =
      (prepareLog k a.b cur).take 6 := by
    have eq3 : reg u3 .x10 + 1 = cur + 1 := congrArg (· + (1 : Address)) (reg10 start3)
    unfold prepareLog
    rw [e.located.entry,← eq3,← reg10 start1]
    have eq0 : reg s .x2 + 136 = slot .linuxRV a.b 24 := by rw [reg2 sp];rfl
    have eq2 : reg u2 .x2 + 112 = slot .linuxRV a.b 0 := by rw [reg2 sp2];rfl
    have eq4 : reg u4 .x2 + 113 = slot .linuxRV a.b 1 := by rw [reg2 sp4];rfl
    have eq5 : reg u5 .x2 + 120 = slot .linuxRV a.b 8 := by rw [reg2 sp5];rfl
    rw [← eq0,← eq2,← eq4,← eq5]
    cases k <;> rfl

private theorem secondByte (k : Field) (e : Loaded l a) {u3 : RAMMachine} {cur : Address} {lo : UInt8}
    (p3 : At (a := a) l u3 (wordOffset k+10)) (sp3 : HasWord u3 2 (a.b.fp .linuxRV))
    (start3 : HasWord u3 10 cur) (two3 : HasWord u3 13 2)
    (read1 : inside a.b.input (cur+1) 1) (byte1 : bytes a u3 (cur+1).toNat = lo) :
    ∃ u4 u5 u6, Runs a [observe (address l.actualEntry (wordOffset k+10)) (wordOffset k+10) u3,
      observe (address l.actualEntry (wordOffset k+14)) (wordOffset k+14) u4,
      observe (address l.actualEntry (wordOffset k+18)) (wordOffset k+18) u5] u3 u6 ∧
      HasWord u4 2 (a.b.fp .linuxRV) ∧ HasWord u5 2 (a.b.fp .linuxRV) ∧
      At (a := a) l u6 (wordOffset k+20) ∧
      ByteWrite (bytes a u3) (bytes a u5) (slot .linuxRV a.b 1) lo ∧
      bytes a u6 = written (bytes a u5) (slot .linuxRV a.b 8) 2 ∧
      ∀ {j v}, xreg j ≠ xreg 14 → HasWord u3 j v → HasWord u6 j v := by
  have g := e.geometry
  obtain ⟨r3,p4⟩ := one_load1 e p3 (src := 10) (dst := 14)
    (by cases k <;> decide +kernel) (prep10 k u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ start3 1 rfl (cur+1)
    rfl ⟨by decide,Nat.mod_one _,.inr (.inl read1)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data3 : mappedBytes (mapping a u3) (cur+1) 1 = lo.toBitVec := by
    rw [readByte,byte1]
  rw [data3] at r3 p4
  let u4 := regStep l.actualEntry (wordOffset k+10) u3 14 (lo.toBitVec.zeroExtend 64)
  have src4 : HasWord u4 14 (lo.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have wd3 : instructionWidth (wordOffset k+10) = 4 := by cases k <;> rfl
  rw [wd3] at p4
  change At (a := a) l u4 (wordOffset k+14) at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  have acc4 := g.slotInside (i := 1) (n := 1) (by decide) (by decide)
  have ok4 : canWrite a.b (slot .linuxRV a.b 1) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inl acc4)⟩
  obtain ⟨r4,p5⟩ := one_store1 e p4 (base := 2) (src := 14)
    (by cases k <;> decide +kernel) (prep14 k u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (slot .linuxRV a.b 1) sp4 src4 113 rfl rfl ok4 (Nat.mod_one _)
  have trunc4 : (lo.toBitVec.zeroExtend 64).setWidth (8*1) = lo.toBitVec := by simp
  rw [trunc4] at r4 p5
  let u5 := storeStep l.actualEntry (wordOffset k+14) u4
    (a.physical (slot .linuxRV a.b 1)) 1 lo.toBitVec
  have m4 : ByteWrite (bytes a u3) (bytes a u5) (slot .linuxRV a.b 1) lo := by
    rw [show bytes a u3 = bytes a u4 from bytes_mem_congr rfl]
    exact storeOctet (s := u4) e (wordOffset k+14) ok4 (subvalid g.scratch acc4) lo
  have wd4 : instructionWidth (wordOffset k+14) = 4 := by cases k <;> rfl
  rw [wd4] at p5
  change At (a := a) l u5 (wordOffset k+18) at p5
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.storeKeep
  have two5 : HasWord u5 13 2 := HasWord.storeKeep (two3.regKeep (by decide))
  have ok5 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨r5,p6⟩ := one_store8 e p5 (base := 2) (src := 13)
    (by cases k <;> decide +kernel) (prep18 k u5 (e.controls _ p5.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (slot .linuxRV a.b 8) sp5 two5 120 rfl rfl ok5.1 ok5.1.2.1
  let u6 := storeStep l.actualEntry (wordOffset k+18) u5
    (a.physical (slot .linuxRV a.b 8)) 8 ((2 : Address).setWidth (8*8))
  have wd5 : instructionWidth (wordOffset k+18) = 2 := by cases k <;> rfl
  rw [wd5] at p6
  change At (a := a) l u6 (wordOffset k+20) at p6
  refine ⟨u4,u5,u6,r3.append (r4.append r5),sp4,sp5,p6,m4,?_,?_⟩
  · exact slot_store (s := u5) (off := wordOffset k+18) (w := 2) e ok5
  intro j v ne old
  have h4 : HasWord u4 j v := old.regKeep ne
  have h5 : HasWord u5 j v := h4.storeKeep
  exact h5.storeKeep

theorem stagePair (k : Field) (e : Loaded l a) (c : Children RAMMachine)
    {cur : Address} {hi lo : UInt8} {xs : Wire}
    (p0 : At (a := a) l s (wordOffset k)) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (start : HasWord s 10 cur) (two : HasWord s 13 2)
    (input : Span a.b (bytes a s) cur (hi::lo::xs)) :
    ∃ t, Route engine .linuxRV a.b c (((prepareLog k a.b cur).take 6).map Observation.step) s t ∧
      At (a := a) l t (wordOffset k + 20) ∧
      Prepared .linuxRV a.b (bytes a s) (bytes a t) cur hi lo ∧
      ∀ {j v}, xreg j ≠ xreg 14 → HasWord s j v → HasWord t j v := by
  have g := e.geometry
  obtain ⟨⟨read0,hit0,byte0⟩,⟨read1,hit1,byte1⟩⟩ := input.pair
  have sp0 := sp
  have ok0 := wordSlot g (d := 136) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e p0 (base := 2) (src := 10)
    (by cases k <;> decide +kernel) (prep0 k s (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (slot .linuxRV a.b 24) sp0 start 136 rfl rfl ok0.1 ok0.1.2.1
  let u1 := storeStep l.actualEntry (wordOffset k) s
    (a.physical (slot .linuxRV a.b 24)) 8 ((cur : Address).setWidth (8*8))
  have stash : Stashed .linuxRV a.b (bytes a s) (bytes a u1) cur :=
    Stashed.single g rfl (slot_store (s := s) (off := wordOffset k+0) e ok0)
  have wd0 : instructionWidth (wordOffset k) = 2 := by cases k <;> rfl
  rw [wd0] at p1
  change At (a := a) l u1 (wordOffset k+2) at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.storeKeep
  have start1 : HasWord u1 10 cur := start.storeKeep
  obtain ⟨r1,p2⟩ := one_load1 e p1 (src := 10) (dst := 14)
    (by cases k <;> decide +kernel) (prep2 k u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ start1 0 rfl cur
    (by change cur + 0#64 = _;simp) ⟨by decide,Nat.mod_one _,.inr (.inl read0)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data1 : mappedBytes (mapping a u1) cur 1 = hi.toBitVec := by
    rw [readByte,stash.changed.input g (decoderFit _) hit0,byte0]
  rw [data1] at r1 p2
  let u2 := regStep l.actualEntry (wordOffset k+2) u1 14 (hi.toBitVec.zeroExtend 64)
  have src2 : HasWord u2 14 (hi.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have wd1 : instructionWidth (wordOffset k+2) = 4 := by cases k <;> rfl
  rw [wd1] at p2
  change At (a := a) l u2 (wordOffset k+6) at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have acc2 := g.slotInside (i := 0) (n := 1) (by decide) (by decide)
  have ok2 : canWrite a.b (slot .linuxRV a.b 0) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inl acc2)⟩
  obtain ⟨r2,p3⟩ := one_store1 e p2 (base := 2) (src := 14)
    (by cases k <;> decide +kernel) (prep6 k u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (slot .linuxRV a.b 0) sp2 src2 112 rfl rfl ok2 (Nat.mod_one _)
  have trunc2 : (hi.toBitVec.zeroExtend 64).setWidth (8*1) = hi.toBitVec := by simp
  rw [trunc2] at r2 p3
  let u3 := storeStep l.actualEntry (wordOffset k+6) u2
    (a.physical (slot .linuxRV a.b 0)) 1 hi.toBitVec
  have m2 : ByteWrite (bytes a u1) (bytes a u3) (slot .linuxRV a.b 0) hi := by
    rw [show bytes a u1 = bytes a u2 from bytes_mem_congr rfl]
    exact storeOctet (s := u2) e (wordOffset k+6) ok2 (subvalid g.scratch acc2) hi
  have wd2 : instructionWidth (wordOffset k+6) = 4 := by cases k <;> rfl
  rw [wd2] at p3
  change At (a := a) l u3 (wordOffset k+10) at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.storeKeep
  have start3 : HasWord u3 10 cur := by
    apply HasWord.storeKeep
    exact start1.regKeep (by decide)
  have two3 : HasWord u3 13 2 := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    exact two.storeKeep
  obtain ⟨u4,u5,u6,r3,sp4,sp5,p6,m4,count,kept⟩ := secondByte k e p3 sp3 start3 two3 read1
    (((stash.copyFirst g m2).input g (decoderFit _) hit1).trans byte1)
  have done := stash.prepare g m2 m4 count
  have path := r0.path.append (r1.path.append (r2.path.append r3.path))
  have log := events e k u1 u2 u3 u4 u5 sp sp2 sp4 sp5 start1 start3
  change Path engine .linuxRV a.b [_,_,_,_,_,_] s u6 at path
  have scope : Scoped .linuxRV a.b ((prepareLog k a.b cur).take 6) :=
    fun ev he => prepareScope k e read0 read1 ev (List.mem_of_mem_take he)
  refine ⟨u6,.block ?_ scope,p6,done,?_⟩
  · rw [← log]
    exact path
  intro j v ne before
  have h1 : HasWord u1 j v := before.storeKeep
  have h2 : HasWord u2 j v := h1.regKeep ne
  have h3 : HasWord u3 j v := h2.storeKeep
  exact kept ne h3

end Quic.OnClientHello.RISCV64
