import Proofs.QuicDerTimeRISCV64Ready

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

def headerLog (b : Buffers) : List Event :=
  [⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 30,4,[(.read,b.tlv,8)]⟩,
   ⟨b.entry + 34,4,[(.read,b.tlv+8,8)]⟩,
   ⟨b.entry + 38,4,[(.read,b.tlv+16,8)]⟩,
   ⟨b.entry + 42,4,[]⟩,
   ⟨b.entry + 46,4,[]⟩]

theorem seen11 {v : Address} (h : HasWord s 11 v) : reg s .x11 = v := by
  change s.regs.get? .x11 = some v at h
  simp [reg,h]

theorem header (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (headerLog a.b) s t ∧ Header a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes a s) := c.saving
  obtain ⟨view,spill⟩ := h.done
  have bank : Bank a (bytes a s) := ⟨view,spill,by intro hh; contradiction⟩
  obtain ⟨h0,h1,h2⟩ := tlvCells e
  obtain ⟨w0,w1,w2⟩ := view.header e.geometry e.source
  have base : HasWord s 10 a.b.base := (c.kept .x10 (by decide) (by decide) (by decide)).trans e.base
  have tlv : HasWord s 11 a.b.tlv := (c.kept .x11 (by decide) (by decide) (by decide)).trans e.tlv
  have out : HasWord s 12 a.b.output := (c.kept .x12 (by decide) (by decide) (by decide)).trans e.output
  have p : At (a := a) load s 28 := ⟨by rw [←e.link.current];exact c.pc,c.frame.1⟩
  obtain ⟨r0,p1⟩ := one_add e p (by decide) (lhs := 0) (rhs := 12) (dst := 22)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0#64 _ rfl out rfl
  rw [BitVec.zero_add] at r0 p1
  let u1 := regStep load.actualEntry 28 s 22 a.b.output
  change At (a := a) load u1 30 at p1
  have tlv1 : HasWord u1 11 a.b.tlv := (tlv).regKeep (by decide)
  have val0 : mappedBytes (mapping a u1) (a.b.tlv) 8 = BitVec.ofNat 64 a.input.tag.toNat :=
    (mappedWord (m := bytes a s) (subvalid e.geometry.event h0) rfl).trans w0
  obtain ⟨r1,p2⟩ := one_load8 e p1 (by decide) (src := 11) (dst := 21)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ tlv1 0 rfl
    (a.b.tlv) (by exact BitVec.add_zero _) ⟨.inr (.inr rfl),e.geometry.tlvAlign,.inl h0⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at r1 p2
  let u2 := regStep load.actualEntry 30 u1 21 (BitVec.ofNat 64 a.input.tag.toNat)
  change At (a := a) load u2 34 at p2
  have tlv2 : HasWord u2 11 a.b.tlv := ((tlv).regKeep (by decide)).regKeep (by decide)
  have val1 : mappedBytes (mapping a u2) (a.b.tlv+8) 8 = BitVec.ofNat 64 a.b.start :=
    (mappedWord (m := bytes a s) (subvalid e.geometry.event h1) rfl).trans w1
  obtain ⟨r2,p3⟩ := one_load8 e p2 (by decide) (src := 11) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ tlv2 8 rfl
    (a.b.tlv+8) rfl ⟨.inr (.inr rfl),(headerCell e 1 (by decide)).2,.inl h1⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at r2 p3
  let u3 := regStep load.actualEntry 34 u2 5 (BitVec.ofNat 64 a.b.start)
  change At (a := a) load u3 38 at p3
  have tlv3 : HasWord u3 11 a.b.tlv := (((tlv).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val2 : mappedBytes (mapping a u3) (a.b.tlv+16) 8 = BitVec.ofNat 64 (a.b.start+a.input.content.length) :=
    (mappedWord (m := bytes a s) (subvalid e.geometry.event h2) rfl).trans w2
  obtain ⟨r3,p4⟩ := one_load8 e p3 (by decide) (src := 11) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ tlv3 16 rfl
    (a.b.tlv+16) rfl ⟨.inr (.inr rfl),(headerCell e 2 (by decide)).2,.inl h2⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at r3 p4
  let u4 := regStep load.actualEntry 38 u3 6 (BitVec.ofNat 64 (a.b.start+a.input.content.length))
  change At (a := a) load u4 42 at p4
  have lhs : HasWord u4 10 a.b.base := ((((base).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have start : HasWord u4 5 (BitVec.ofNat 64 a.b.start) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r4,p5⟩ := one_add e p4 (by decide) (lhs := 10) (rhs := 5) (dst := 9)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ _ lhs start rfl
  let u5 := regStep load.actualEntry 42 u4 9 a.b.cursor
  change At (a := a) load u5 46 at p5
  have stop : HasWord u5 6 (BitVec.ofNat 64 (a.b.start+a.input.content.length)) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have start' : HasWord u5 5 (BitVec.ofNat 64 a.b.start) := start.regKeep (by decide)
  obtain ⟨r5,p6⟩ := one_sub e p5 (by decide) (lhs := 6) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop start' rfl
  have eq : BitVec.ofNat 64 (a.b.start+a.input.content.length) - BitVec.ofNat 64 a.b.start =
      BitVec.ofNat 64 a.input.content.length := by rw [BitVec.ofNat_add];bv_omega
  rw [eq] at r5 p6
  let u6 := regStep load.actualEntry 46 u5 6 (BitVec.ofNat 64 a.input.content.length)
  change At (a := a) load u6 50 at p6
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  simp only [observe,e.width,List.cons_append,List.nil_append,seen11 tlv1,seen11 tlv2,seen11 tlv3] at run
  refine ⟨u6,?_,⟨?_,c.frame.mem p6.frame rfl,?_,bank,?_⟩,?_,?_,word_set (validReg _ (by decide)) _⟩
  · unfold headerLog
    rw [e.link.current]
    exact run
  · rw [e.link.current];exact p6.pc
  · exact ((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((word_set (n := 22) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)
  · exact ((((word_set (n := 21) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)

end Quic.DerTime.RISCV64
