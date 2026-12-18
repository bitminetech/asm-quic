import Proofs.QuicCertExtsRISCV64Finish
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


structure Begun (a : Invocation) (s : RAMMachine) : Prop where
  active : Live a s 42
  base : HasWord s 9 (a.b.base)
  count : HasWord s 19 (BitVec.ofNat 64 a.input.size)
  first : HasWord s 18 (BitVec.ofNat 64 a.b.start)

theorem spanCells (e : Loaded load a) :
    inside a.b.input a.b.span 8 ∧ inside a.b.input (a.b.span+8) 8 ∧
      (a.b.span+8).toNat % 8 = 0 := by
  have g := e.geometry
  have ok : 8+8 ≤ a.b.input.size := by change _ ≤ 16; decide
  have z := HeapAlloc.Registered.inside_offset g.event (d := 0) (w := 8)
    (by change 0+8 ≤ 16; decide) (by decide)
  have pos : (a.b.span+8).toNat = a.b.span.toNat + 8 :=
    HeapAlloc.Registered.offset_nat g.event ok (by decide)
  refine ⟨?_,HeapAlloc.Registered.inside_offset g.event ok (by decide),?_⟩
  · simpa [Buffers.input] using z
  · rw [pos]; have := g.spanAlign; omega

def beginLog (b : Buffers) : List Event :=
  [⟨b.entry + 30,2,[]⟩,
   ⟨b.entry + 32,4,[]⟩,
   ⟨b.entry + 34,4,[(.read,b.span,8)]⟩,
   ⟨b.entry + 38,4,[(.read,b.span+8,8)]⟩]

theorem beginScope (e : Loaded load a) :
    Scoped .linuxRV a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  obtain ⟨c0,c1,_⟩ := spanCells e
  refine Scoped.cons (g.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 34) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.span,8) from .inl c0))) ?_
  refine Scoped.cons (g.observed (d := 38) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.span+8,8) from .inl c1))) ?_
  exact Scoped.empty

theorem beginPath (e : Loaded load a) (c : Pushed a s 13 30) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Begun a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes a s) := c.saving
  obtain ⟨view,spill⟩ := h.done
  have bank : Bank a (bytes a s) := ⟨view,spill⟩
  obtain ⟨h0,h1,align⟩ := spanCells e
  obtain ⟨w0,w1⟩ := view.header e.geometry e.source
  have base : HasWord s 10 a.b.base :=
    (c.kept .x10 (by decide) (by decide) (by decide)).trans e.base
  have span : HasWord s 11 a.b.span :=
    (c.kept .x11 (by decide) (by decide) (by decide)).trans e.span
  have output : HasWord s 12 a.b.output :=
    (c.kept .x12 (by decide) (by decide) (by decide)).trans e.output
  have p0 : At (a := a) load s 30 := ⟨by rw [←e.link.current];exact c.pc,c.frame.1⟩
  have x0 : HasWord s 10 a.b.base := base
  obtain ⟨r0,p1⟩ := one_add e p0 (by decide) (lhs := 0) (rhs := 10) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl x0 rfl
  rw [show (0 : Address) + a.b.base = a.b.base from BitVec.zero_add _] at r0 p1
  let u1 := regStep load.actualEntry 30 s 9 a.b.base
  change At (a := a) load u1 32 at p1
  have x1 : HasWord u1 12 a.b.output := (output).regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_add e p1 (by decide) (lhs := 0) (rhs := 12) (dst := 21)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl x1 rfl
  rw [show (0 : Address) + a.b.output = a.b.output from BitVec.zero_add _] at r1 p2
  let u2 := regStep load.actualEntry 32 u1 21 a.b.output
  change At (a := a) load u2 34 at p2
  have x2 : HasWord u2 11 a.b.span := ((span).regKeep (by decide)).regKeep (by decide)
  have val2 : mappedBytes (mapping a u2) a.b.span 8 = (BitVec.ofNat 64 a.input.size) :=
    (mappedWord (m := bytes a s) (subvalid e.geometry.event h0) rfl).trans w0
  obtain ⟨r2,p3⟩ := one_load8 e p2 (by decide) (src := 11) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x2 0 rfl
    a.b.span (BitVec.add_zero _) ⟨.inr (.inr (.inr rfl)),e.geometry.spanAlign,.inl h0⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at r2 p3
  have see2 : reg u2 .x11 = a.b.span := by
    have val : u2.regs.get? .x11 = some a.b.span := x2
    simp [reg,val]
  let u3 := regStep load.actualEntry 34 u2 19 (BitVec.ofNat 64 a.input.size)
  change At (a := a) load u3 38 at p3
  have x3 : HasWord u3 11 a.b.span := (((span).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val3 : mappedBytes (mapping a u3) (a.b.span+8) 8 = (BitVec.ofNat 64 a.b.start) :=
    (mappedWord (m := bytes a s) (subvalid e.geometry.event h1) rfl).trans w1
  obtain ⟨r3,p4⟩ := one_load8 e p3 (by decide) (src := 11) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x3 8 rfl
    (a.b.span+8) rfl ⟨.inr (.inr (.inr rfl)),align,.inl h1⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at r3 p4
  have see3 : reg u3 .x11 = a.b.span := by
    have val : u3.regs.get? .x11 = some a.b.span := x3
    simp [reg,val]
  let u4 := regStep load.actualEntry 38 u3 18 (BitVec.ofNat 64 a.b.start)
  change At (a := a) load u4 42 at p4
  have run := r0.append (r1.append (r2.append r3))
  simp only [observe,e.width,List.cons_append,List.nil_append,see2,see3] at run
  refine ⟨u4,?_,⟨?_,c.frame.mem p4.frame rfl,?_,bank,?_⟩,?_,?_,word_set (validReg _ (by decide)) _⟩
  · unfold beginLog
    rw [e.link.current];exact run
  · rw [e.link.current];exact p4.pc
  · exact ((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 21) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact (((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)

end Quic.CertExts.RISCV64
