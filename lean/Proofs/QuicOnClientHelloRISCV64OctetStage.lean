import Proofs.QuicOnClientHelloRISCV64OctetScope
import Proofs.QuicOnClientHelloRISCV64WordScope

noncomputable section
namespace Quic.OnClientHello.RISCV64.Octet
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

private theorem events (e : Loaded l a) (k : ByteField) {cur : Address} (s u1 u2 u3 u4 : RAMMachine)
      (sp : HasWord s 2 (a.b.fp .linuxRV)) (sp2 : HasWord u2 2 (a.b.fp .linuxRV))
      (sp4 : HasWord u4 2 (a.b.fp .linuxRV)) (start1 : HasWord u1 10 cur) :
      [observe (address l.actualEntry (wordOffset k)) (wordOffset k) s,
       observe (address l.actualEntry (wordOffset k+2)) (wordOffset k+2) u1,
       observe (address l.actualEntry (wordOffset k+6)) (wordOffset k+6) u2,
       observe (address l.actualEntry (wordOffset k+10)) (wordOffset k+10) u3,
       observe (address l.actualEntry (wordOffset k+12)) (wordOffset k+12) u4] =
      (prepareLog k a.b cur).take 5 := by
    unfold prepareLog
    rw [e.located.entry,← reg10 start1]
    have eq0 : reg s .x2 + 136 = slot .linuxRV a.b 24 := by rw [reg2 sp];rfl
    have eq2 : reg u2 .x2 + 112 = slot .linuxRV a.b 0 := by rw [reg2 sp2];rfl
    have eq4 : reg u4 .x2 + 120 = slot .linuxRV a.b 8 := by rw [reg2 sp4];rfl
    rw [← eq0,← eq2,← eq4]
    cases k <;> rfl

private theorem countOne (k : ByteField) (e : Loaded l a) {u3 : RAMMachine}
    (p3 : At (a := a) l u3 (wordOffset k+10)) (sp3 : HasWord u3 2 (a.b.fp .linuxRV)) :
    ∃ u4 u5, Runs a [observe (address l.actualEntry (wordOffset k+10)) (wordOffset k+10) u3,
      observe (address l.actualEntry (wordOffset k+12)) (wordOffset k+12) u4] u3 u5 ∧
      HasWord u4 2 (a.b.fp .linuxRV) ∧ At (a := a) l u5 (wordOffset k+14) ∧
      bytes a u5 = written (bytes a u3) (slot .linuxRV a.b 8) 1 ∧
      ∀ {j v}, xreg j ≠ xreg 5 → HasWord u3 j v → HasWord u5 j v := by
  have g := e.geometry
  obtain ⟨r3,p4⟩ := one_reg e p3 (n := 5) (by cases k <;> decide +kernel)
    (prep10 k u3 (e.controls _ p3.frame).2.1) (validReg _ (by decide)) 1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u4 := regStep l.actualEntry (wordOffset k+10) u3 5 1
  have wd3 : instructionWidth (wordOffset k+10) = 2 := by cases k <;> rfl
  rw [wd3] at p4
  change At (a := a) l u4 (wordOffset k+12) at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  have one : HasWord u4 5 1 := word_set (validReg _ (by decide)) _
  have ok4 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨r4,p5⟩ := one_store8 e p4 (base := 2) (src := 5)
    (by cases k <;> decide +kernel) (prep12 k u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _
    (slot .linuxRV a.b 8) sp4 one 120 rfl rfl ok4.1 ok4.1.2.1
  let u5 := storeStep l.actualEntry (wordOffset k+12) u4
    (a.physical (slot .linuxRV a.b 8)) 8 ((1 : Address).setWidth (8*8))
  have count : bytes a u5 = written (bytes a u3) (slot .linuxRV a.b 8) 1 := by
    rw [show bytes a u3 = bytes a u4 from bytes_mem_congr rfl]
    exact slot_store (s := u4) (off := wordOffset k+12) (w := 1) e ok4
  have wd4 : instructionWidth (wordOffset k+12) = 2 := by cases k <;> rfl
  rw [wd4] at p5
  change At (a := a) l u5 (wordOffset k+14) at p5
  refine ⟨u4,u5,r3.append r4,sp4,p5,count,?_⟩
  intro j v ne old
  have h4 : HasWord u4 j v := old.regKeep ne
  exact h4.storeKeep

theorem stageByte (k : ByteField) (e : Loaded l a) (c : Children RAMMachine)
    {cur : Address} {hi : UInt8} {xs : Wire}
    (p0 : At (a := a) l s (wordOffset k)) (sp : HasWord s 2 (a.b.fp .linuxRV))
    (start : HasWord s 10 cur)
    (input : Span a.b (bytes a s) cur (hi::xs)) :
    ∃ t, Route engine .linuxRV a.b c (((prepareLog k a.b cur).take 5).map Observation.step) s t ∧
      At (a := a) l t (wordOffset k + 14) ∧
      BytePrep .linuxRV a.b (bytes a s) (bytes a t) cur hi ∧
      ∀ {j v}, xreg j ≠ xreg 5 → HasWord s j v → HasWord t j v := by
  have g := e.geometry
  have head := input.location (i := 0) (by simp)
  simp only [show cur + BitVec.ofNat 64 0 = cur by simp,List.getElem_cons_zero] at head
  obtain ⟨_,read0,hit0,byte0⟩ := head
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
  obtain ⟨r1,p2⟩ := one_load1 e p1 (src := 10) (dst := 5)
    (by cases k <;> decide +kernel) (prep2 k u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ start1 0 rfl cur
    (by change cur + 0#64 = _;simp) ⟨by decide,Nat.mod_one _,.inr (.inl read0)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have data1 : mappedBytes (mapping a u1) cur 1 = hi.toBitVec := by
    rw [readByte,stash.changed.input g (decoderFit _) hit0,byte0]
  rw [data1] at r1 p2
  let u2 := regStep l.actualEntry (wordOffset k+2) u1 5 (hi.toBitVec.zeroExtend 64)
  have src2 : HasWord u2 5 (hi.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have wd1 : instructionWidth (wordOffset k+2) = 4 := by cases k <;> rfl
  rw [wd1] at p2
  change At (a := a) l u2 (wordOffset k+6) at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have acc2 := g.slotInside (i := 0) (n := 1) (by decide) (by decide)
  have ok2 : canWrite a.b (slot .linuxRV a.b 0) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inl acc2)⟩
  obtain ⟨r2,p3⟩ := one_store1 e p2 (base := 2) (src := 5)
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
  obtain ⟨u4,u5,ran,sp4,p5,count,preserve⟩ := countOne k e p3 sp3
  have save : bytes a u1 = written (bytes a s) (slot .linuxRV a.b 24) cur :=
    slot_store (s := s) (off := wordOffset k) (w := cur) e ok0
  have done : BytePrep .linuxRV a.b (bytes a s) (bytes a u5) cur hi :=
    BytePrep.stage g save m2 count
  have path := r0.path.append (r1.path.append (r2.path.append ran.path))
  have log := events e k s u1 u2 u3 u4 sp sp2 sp4 start1
  change Path engine .linuxRV a.b [_,_,_,_,_] s u5 at path
  rw [log] at path
  have scope : Scoped .linuxRV a.b ((prepareLog k a.b cur).take 5) :=
    fun ev he => prepareScope k e read0 ev (List.mem_of_mem_take he)
  refine ⟨u5,.block path scope,p5,done,?_⟩
  intro j v ne before
  have h1 : HasWord u1 j v := before.storeKeep
  have h2 : HasWord u2 j v := h1.regKeep ne
  have h3 : HasWord u3 j v := h2.storeKeep
  exact preserve ne h3

end Quic.OnClientHello.RISCV64.Octet
