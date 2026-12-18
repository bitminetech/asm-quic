import Proofs.QuicDerTimeRISCV64CalendarYear

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n : Nat}

structure DateReg (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))

def dateReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 198,2,[(.read,frameBase b+136,8)]⟩,
   ⟨b.entry + 200,4,[(.read,frameBase b+144,8)]⟩]

theorem dateRead (e : Loaded load a) (c : YearReg a s n (yearWord a.input n) 198) :
    ∃ t, Runs a (dateReadLog a.b) s t ∧ DateReg a t n 202 := by
  have h := c.fields.live
  have a0 : frameBase a.b + 136 = a.b.field .linuxRV 1 := (fieldPlace a 1).symm
  have a1 : frameBase a.b + 144 = a.b.field .linuxRV 2 := (fieldPlace a 2).symm
  have p0 : At (a := a) load s 198 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have sp0 := h.stack
  obtain ⟨r0,p1⟩ := one_load8 e p0 (by decide) (src := 2) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp0 136 rfl
    _ a0 (fieldReadable e 1 (by decide)) (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val0 : mappedBytes (mapping a s) (a.b.field .linuxRV 1) 8 = value a.input n 1 :=
    c.fields.read e 1 (by decide)
  rw [val0] at r0 p1
  let u1 := regStep load.actualEntry 198 s 19 (value a.input n 1)
  change At (a := a) load u1 200 at p1
  have sp1 : HasWord u1 2 (frameBase a.b) := sp0.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (by decide) (src := 2) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 144 rfl
    _ a1 (fieldReadable e 2 (by decide)) (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val1 : mappedBytes (mapping a u1) (a.b.field .linuxRV 2) 8 = value a.input n 2 :=
    c.fields.read e 2 (by decide)
  rw [val1] at r1 p2
  let u2 := regStep load.actualEntry 200 u1 20 (value a.input n 2)
  change At (a := a) load u2 202 at p2
  have sp2 : HasWord u2 2 (frameBase a.b) := sp1.regKeep (by decide)
  have path := r0.append (r1)
  simp only [observe,e.width,List.cons_append,List.nil_append,reg2 sp0,reg2 sp1] at path
  refine ⟨u2,?_,⟨⟨?_,h.frame.mem p2.frame rfl,sp2,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_⟩
  · unfold dateReadLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p2.pc
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact ((c.year).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (n := 20) (validReg _ (by decide)) _

theorem dateReadScope (e : Loaded load a) :
    Scoped .linuxRV a.b (dateReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 198) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+136,8) from .inr (.inr (Geometry.inStack (frameStore e 136 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+144,8) from .inr (.inr (Geometry.inStack (frameStore e 144 8 (by decide) (by decide))))))) ?_
  exact Scoped.empty

structure ClockRegs (a : Invocation) (s : RAMMachine) (n off : Nat) : Prop where
  fields : FieldsAt a s n off
  year : HasWord s 18 (yearWord a.input n)
  month : HasWord s 19 ((value a.input n 1))
  day : HasWord s 20 ((value a.input n 2))
  hour : HasWord s 5 ((value a.input n 3))
  minute : HasWord s 6 ((value a.input n 4))
  second : HasWord s 7 ((value a.input n 5))

def clockReadLog (b : Buffers) : List Event :=
  [⟨b.entry + 270,2,[(.read,frameBase b+152,8)]⟩,
   ⟨b.entry + 272,4,[(.read,frameBase b+160,8)]⟩,
   ⟨b.entry + 274,2,[(.read,frameBase b+168,8)]⟩]

theorem clockRead (e : Loaded load a) (c : DateReg a s n 270) :
    ∃ t, Runs a (clockReadLog a.b) s t ∧ ClockRegs a t n 276 := by
  have h := c.fields.live
  have a0 : frameBase a.b + 152 = a.b.field .linuxRV 3 := (fieldPlace a 3).symm
  have a1 : frameBase a.b + 160 = a.b.field .linuxRV 4 := (fieldPlace a 4).symm
  have a2 : frameBase a.b + 168 = a.b.field .linuxRV 5 := (fieldPlace a 5).symm
  have p0 : At (a := a) load s 270 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  have sp0 := h.stack
  obtain ⟨r0,p1⟩ := one_load8 e p0 (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp0 152 rfl
    _ a0 (fieldReadable e 3 (by decide)) (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val0 : mappedBytes (mapping a s) (a.b.field .linuxRV 3) 8 = value a.input n 3 :=
    c.fields.read e 3 (by decide)
  rw [val0] at r0 p1
  let u1 := regStep load.actualEntry 270 s 5 (value a.input n 3)
  change At (a := a) load u1 272 at p1
  have sp1 : HasWord u1 2 (frameBase a.b) := sp0.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (by decide) (src := 2) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 160 rfl
    _ a1 (fieldReadable e 4 (by decide)) (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val1 : mappedBytes (mapping a u1) (a.b.field .linuxRV 4) 8 = value a.input n 4 :=
    c.fields.read e 4 (by decide)
  rw [val1] at r1 p2
  let u2 := regStep load.actualEntry 272 u1 6 (value a.input n 4)
  change At (a := a) load u2 274 at p2
  have sp2 : HasWord u2 2 (frameBase a.b) := sp1.regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_load8 e p2 (by decide) (src := 2) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp2 168 rfl
    _ a2 (fieldReadable e 5 (by decide)) (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val2 : mappedBytes (mapping a u2) (a.b.field .linuxRV 5) 8 = value a.input n 5 :=
    c.fields.read e 5 (by decide)
  rw [val2] at r2 p3
  let u3 := regStep load.actualEntry 274 u2 7 (value a.input n 5)
  change At (a := a) load u3 276 at p3
  have sp3 : HasWord u3 2 (frameBase a.b) := sp2.regKeep (by decide)
  have path := r0.append (r1.append (r2))
  simp only [observe,e.width,List.cons_append,List.nil_append,reg2 sp0,reg2 sp1,reg2 sp2] at path
  refine ⟨u3,?_,⟨⟨?_,h.frame.mem p3.frame rfl,sp3,h.bank,?_⟩,c.fields.data⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold clockReadLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p3.pc
  · exact (((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.year).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.month).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((c.day).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (n := 7) (validReg _ (by decide)) _

theorem clockReadScope (e : Loaded load a) :
    Scoped .linuxRV a.b (clockReadLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 270) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+152,8) from .inr (.inr (Geometry.inStack (frameStore e 152 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+160,8) from .inr (.inr (Geometry.inStack (frameStore e 160 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 274) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+168,8) from .inr (.inr (Geometry.inStack (frameStore e 168 8 (by decide) (by decide))))))) ?_
  exact Scoped.empty


end Quic.DerTime.RISCV64
