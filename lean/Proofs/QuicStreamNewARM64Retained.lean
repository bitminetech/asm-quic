import Proofs.QuicStreamNewARM64System
import Proofs.QuicStreamNewRetained

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def allocationLog (os : OS) (p : Buffers) (l : Layout) (pick : Option Nat) :=
  (Quic.AllocSlot.ARM64.trace (key os.profile p l pick)).map allocation

abbrev allocKey (a : Invocation os) :=
  key os.profile (buffers a) a.input.layout (selected a.input.layout (original a))

theorem saved_separate (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    (Region.mk (outCell os.profile (buffers a)) 8).Disjoint
      ⟨saveBase (buffers a) + BitVec.ofNat 64 (8*j),8⟩ := by
  rw [← output_address]
  have lo := e.geometry.stackNonWrapping
  rw [(sizes os (buffers a)).stack] at lo
  intro v hv hit
  unfold Region.Contains at hv hit
  dsimp only at hv hit
  rw [save_address e j hi] at hit
  change j < 12 at hi
  unfold outputCell frameBase at hv
  unfold saveBase frameBase at hit
  simp [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at hit hv
  omega

theorem allocation_result (e : Loaded load a) (k : AllocCall a s)
    (h : Certificate s t (allocKey a) (Quic.AllocSlot.ARM64.trace (allocKey a))) :
    View (buffers a) (bytes t.mem) (afterAlloc a.input.layout (original a)) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    (∀ d, selected a.input.layout (original a) = some d →
      wordAt (bytes t.mem) (outputCell (buffers a)) = BitVec.ofNat 64 d) ∧
    (∀ v, untouched os.profile (buffers a) v → (bytes t.mem) v.toNat = (bytes a.initial.mem) v.toNat) ∧
    Scoped os.profile (buffers a) ((Quic.AllocSlot.ARM64.trace (allocKey a)).map allocation) := by
  have g := e.geometry
  have room := Resources.room (p := buffers a) a.input
  refine ⟨k.view.afterAlloc g room (stackMod e) h.result,
    k.spill.keep (fun i hi => unchanged_stack g room (m := original a) h.outside
      (saved_separate e i hi) (save_cell e i hi).read),?_,?_,?_⟩
  · intro d found
    rw [output_address,h.result,allocKey,found]
    exact outputOffset _ _ _ _ _
  · intro v hv
    have away : ¬ (Region.mk (outCell os.profile (buffers a)) 8).Contains v := by
      rw [← output_address]
      exact fun hit => hv.2 (submem (outputCell_fit e).write hit)
    exact (h.outside _ (g.allocOutside room v hv.1 away)).trans (k.frame.outside v hv)
  · apply g.allocatedTrace room (stackMod e) (pick := selected a.input.layout (original a))
    cases os <;> exact h.scope

end Quic.StreamNew.ARM64
