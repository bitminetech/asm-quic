import Proofs.QuicStreamNewRISCV64System
import Proofs.QuicStreamNewRetained

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def allocationLog (p : Buffers) (l : Layout) (pick : Option Nat) :=
  (Quic.AllocSlot.RISCV64.trace (key .linuxRV p l pick)).map allocation

abbrev allocKey (a : Invocation) :=
  key .linuxRV (buffers a) a.input.layout (selected a.input.layout (original a))

theorem saved_separate (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    (Region.mk (outCell .linuxRV (buffers a)) 8).Disjoint
      ⟨saveBase (buffers a) + BitVec.ofNat 64 (8*j),8⟩ := by
  rw [← output_address]
  have lo := e.geometry.stackNonWrapping
  rw [(sizes (buffers a)).stack] at lo
  intro v hv hit
  unfold Region.Contains at hv hit
  dsimp only at hv hit
  rw [save_address e j hi] at hit
  change j < 13 at hi
  unfold outputCell frameBase at hv
  unfold saveBase frameBase at hit
  simp [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at hit hv
  omega

theorem allocation_result (e : Loaded load a) (k : AllocCall a s)
    (h : Certificate a s t (allocKey a) (Quic.AllocSlot.RISCV64.trace (allocKey a))) :
    View (buffers a) (bytes a t) (afterAlloc a.input.layout (original a)) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes a t) ∧
    (∀ d, selected a.input.layout (original a) = some d →
      wordAt (bytes a t) (outputCell (buffers a)) = BitVec.ofNat 64 d) ∧
    (∀ v, untouched .linuxRV (buffers a) v → (bytes a t) v.toNat = (bytes a a.initial) v.toNat) ∧
    Scoped .linuxRV (buffers a) ((Quic.AllocSlot.RISCV64.trace (allocKey a)).map allocation) := by
  have g := e.geometry
  have room := Resources.room (p := buffers a) a.input
  refine ⟨k.view.afterAlloc g room (stackMod e) h.result,
    k.spill.keep (fun i hi => unchanged_stack g room (m := original a) h.outside
      (saved_separate e i hi) (save_cell e i hi).read),?_,?_,?_⟩
  · intro d found
    rw [output_address,h.result,allocKey,found]
    exact outputOffset _ _ _ _ _
  · intro v hv
    have away : ¬ (Region.mk (outCell .linuxRV (buffers a)) 8).Contains v := by
      rw [← output_address]
      exact fun hit => hv.2 (submem (outputCell_fit e).write hit)
    exact (h.outside _ (g.allocOutside room v hv.1 away)).trans (k.frame.2 v hv)
  · apply g.allocatedTrace room (stackMod e) (pick := selected a.input.layout (original a))
    exact h.scope

end Quic.StreamNew.RISCV64
