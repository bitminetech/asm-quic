import Proofs.QuicDerTimeRISCV64Zone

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

def initializeLog (b : Buffers) : List Event :=
  [⟨b.entry + 96,4,[]⟩,
   ⟨b.entry + 100,4,[]⟩]

theorem initializeLoop {n : Nat} (e : Loaded load a) (c : CheckedZone a s n 96) :
    ∃ t, Runs a (initializeLog a.b) s t ∧ Iteration a t n 0 104 := by
  have pos : a.b.cursor = position a.b n 0 := by
    simp [position,offset]
  have zero : count n 0 = n := rfl
  have h := c.active
  have p : At (a := a) load s 96 := ⟨by rw [←e.link.current];exact h.pc,h.frame.1⟩
  obtain ⟨r0,p1⟩ := one_addi e p (by decide) (src := 2) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall])
    _ h.stack 128 rfl
  have eq : frameBase a.b + sign_extend (m := 64) (128 : BitVec 12) = a.b.field .linuxRV 0 := by
    rw [Buffers.field,stageBase,BitVec.add_assoc];rfl
  rw [eq] at r0 p1
  let u1 := regStep load.actualEntry 96 s 19 (a.b.field .linuxRV 0)
  change At (a := a) load u1 100 at p1
  have sp : HasWord u1 2 (frameBase a.b) := h.stack.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_addi e p1 (by decide) (src := 2) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ sp 176 rfl
  have endEq : frameBase a.b + sign_extend (m := 64) (176 : BitVec 12) = a.b.stage .linuxRV + 64 := by
    rw [stageBase,BitVec.add_assoc];rfl
  rw [endEq] at r1 p2
  let u2 := regStep load.actualEntry 100 u1 20 (a.b.stage .linuxRV+64)
  change At (a := a) load u2 104 at p2
  have run := r0.append r1
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨u2,?_,⟨?_,?_,?_,word_set (validReg _ (by decide)) _,?_,?_⟩,h.bank,?_,?_,
    h.frame.mem p2.frame rfl,sp.regKeep (by decide)⟩
  · unfold initializeLog
    rw [e.link.current];exact run
  · rw [←pos];exact (c.pos.regKeep (by decide)).regKeep (by decide)
  · rw [zero];exact (c.width.regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)
  · exact (c.tag.regKeep (by decide)).regKeep (by decide)
  · exact (h.out.regKeep (by decide)).regKeep (by decide)
  · intro i hi; omega
  · rw [e.link.current];exact p2.pc

end Quic.DerTime.RISCV64
