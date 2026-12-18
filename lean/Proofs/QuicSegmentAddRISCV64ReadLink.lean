import Proofs.QuicSegmentAddRISCV64Bounds
import Proofs.QuicSegmentAddChain


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {pos anchor node : Nat} {ns : List Nat}

def linkLog (b : Buffers) (anchor : Nat) : List Event :=
  [⟨b.entry + 64,4,[(.read,b.state + BitVec.ofNat 64 (anchor),8)]⟩]

theorem linkScope (e : Loaded load a) (cur : Cursor a.x m pos anchor ns) :
    Scoped .linuxRV a.b (linkLog a.b anchor) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  have h := linkCell g e.input.extent cur
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.state + BitVec.ofNat 64 (anchor),8) from .inr (.inr (.inl h))))) ?_
  exact Scoped.empty

theorem readLink (e : Loaded load a) (cur : Cursor a.x m pos anchor ns)
    (c : Iteration a s 64 m pos anchor) :
    ∃ t, Runs a (linkLog a.b anchor) s t ∧
      Linked a t m pos anchor (StreamDropRx.first ns) 68 := by
  have h := c.active
  have w := linkWord e.geometry e.input.extent cur c.arena
  have p24 : At (a := a) load s 64 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have x24 : HasWord s 22 (a.b.state + BitVec.ofNat 64 (anchor)) := c.link
  have val24 : mappedBytes (mapping a s) (a.b.state + BitVec.ofNat 64 (anchor)) 8 = (BitVec.ofNat 64 (StreamDropRx.first ns)) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r24,p25⟩ := one_load8 e p24 (by decide) (src := 22) (dst := 23)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x24 0 rfl
    (a.b.state + BitVec.ofNat 64 (anchor)) (BitVec.add_zero _) ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val24] at r24 p25
  have see24 : reg s .x22 = a.b.state + BitVec.ofNat 64 (anchor) := by
    have val : s.regs.get? .x22 = some (a.b.state + BitVec.ofNat 64 (anchor)) := x24
    simp [reg,val]
  let u25 := regStep load.actualEntry 64 s 23 (BitVec.ofNat 64 (StreamDropRx.first ns))
  change At (a := a) load u25 68 at p25
  simp only [observe,e.width,see24] at r24
  refine ⟨u25,?_,⟨⟨?_,h.frame.mem p25.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,c.arena⟩,
    word_set (validReg _ (by decide)) _⟩
  · unfold linkLog
    rw [e.entry]
    exact r24
  · rw [e.entry];exact p25.pc
  · exact (h.stack).regKeep (by decide)
  · exact (h.out).regKeep (by decide)
  · exact (c.state).regKeep (by decide)
  · exact (c.limit).regKeep (by decide)
  · exact (c.position).regKeep (by decide)
  · exact (c.source).regKeep (by decide)
  · exact (c.link).regKeep (by decide)

end Quic.SegmentAdd.RISCV64
