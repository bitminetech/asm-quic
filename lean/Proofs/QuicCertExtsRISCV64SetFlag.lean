import Proofs.QuicCertExtsRISCV64Pending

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



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

def noncriticalLog (b : Buffers) : List Event :=
  [⟨b.entry + 302,2,[]⟩]

theorem noncriticalScope (e : Loaded load a) :
    Scoped .linuxRV a.b (noncriticalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 302) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem noncritical (e : Loaded load a) (c : Lookup a s 302 d) :
    ∃ t, Runs a (noncriticalLog a.b) s t ∧ Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      Pending a t (prepOffset .field 0) d (d.pos+d.width) false := by
  have m := c.key.measured
  have b := m.ready
  have h := b.active
  have p108 : At (a := a) load s 302 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r108,p109⟩ := one_addi e p108 (by decide) (src := 0) (dst := 25)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (0) rfl
  let u109 := regStep load.actualEntry 302 s 25 (0#64)
  change At (a := a) load u109 304 at p109
  have path := r108
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u109,?_,ChangedWithin.refl _ _ _,⟨⟨?_,h.frame.mem p109.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_⟩
  · unfold noncriticalLog;rw [e.link.current];exact path
  · rw [e.link.current];exact p109.pc
  · exact (h.stack).regKeep (by decide)
  · exact (h.out).regKeep (by decide)
  · exact (b.base).regKeep (by decide)
  · exact (b.pos).regKeep (by decide)
  · exact (b.stop).regKeep (by decide)
  · exact (b.table).regKeep (by decide)
  · exact (m.limit).regKeep (by decide)
  · exact (m.first).regKeep (by decide)
  · exact (m.widthWord).regKeep (by decide)
  · exact (c.key.packedWord).regKeep (by decide)
  · exact word_set (n := 25) (validReg _ (by decide)) _

def criticalFlagLog (b : Buffers) : List Event :=
  [⟨b.entry + 364,4,[]⟩,
   ⟨b.entry + 366,2,[]⟩]

theorem criticalFlagScope (e : Loaded load a) :
    Scoped .linuxRV a.b (criticalFlagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 364) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 366) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem criticalFlag (e : Loaded load a) (c : Pending a s 364 d i false) (vals : Values s tag first last) :
    ∃ t, Runs a (criticalFlagLog a.b) s t ∧ Work .linuxRV a.b (bytes a s) (bytes a t) ∧
      Pending a t (prepOffset .octets 0) d (last) true := by
  have m := c
  have b := m.ready
  have h := b.active
  have p130 : At (a := a) load s 364 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r130,p131⟩ := one_addi e p130 (by decide) (src := 0) (dst := 25)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (1) rfl
  let u131 := regStep load.actualEntry 364 s 25 (1#64)
  change At (a := a) load u131 366 at p131
  have rhs131 : HasWord u131 15 (BitVec.ofNat 64 last) := (vals.lastWord).regKeep (by decide)
  obtain ⟨r131,p132⟩ := one_add e p131 (by decide) (lhs := 0) (rhs := 15) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl rhs131 rfl
  rw [BitVec.zero_add] at r131 p132
  let u132 := regStep load.actualEntry 366 u131 18 (BitVec.ofNat 64 last)
  change At (a := a) load u132 368 at p132
  have path := r130.append (r131)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u132,?_,ChangedWithin.refl _ _ _,⟨⟨?_,h.frame.mem p132.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_⟩
  · unfold criticalFlagLog;rw [e.link.current];exact path
  · rw [e.link.current];exact p132.pc
  · exact ((h.stack).regKeep (by decide)).regKeep (by decide)
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact ((b.base).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 18) (validReg _ (by decide)) _
  · exact ((b.stop).regKeep (by decide)).regKeep (by decide)
  · exact ((b.table).regKeep (by decide)).regKeep (by decide)
  · exact ((m.limit).regKeep (by decide)).regKeep (by decide)
  · exact ((m.first).regKeep (by decide)).regKeep (by decide)
  · exact ((m.widthWord).regKeep (by decide)).regKeep (by decide)
  · exact ((c.packedWord).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 25) (validReg _ (by decide)) _).regKeep (by decide)

end Quic.CertExts.RISCV64
