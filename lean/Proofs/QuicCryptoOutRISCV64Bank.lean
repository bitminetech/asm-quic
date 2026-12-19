import Proofs.QuicCryptoOutRISCV64Call
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem requestAddr (b : Buffers) :
    b.allocRequest .linuxRV = frameBase b + 112 := rfl

theorem outputAddr (b : Buffers) :
    b.allocRequest .linuxRV + 8 = frameBase b + 120 := by
  rw [requestAddr,BitVec.add_assoc];rfl

def SavedSlot (a : Invocation) (v : Address) :=
  inside (a.b.stack .linuxRV) v 8 ∧
  (v.toNat+8 ≤ (frameBase a.b).toNat+112)

theorem Bank.keep {m u : Bytes} (e : Loaded load a) (b : Bank a m)
    (same : ∀ v, SavedSlot a v → wordAt u v = wordAt m v) :
    Bank a u := by
  refine ⟨b.spill.keep ?_⟩
  · intro i hi
    apply same
    refine ⟨(save_cell e i hi).read,?_⟩
    rw [save_address e i hi]
    unfold saveBase buffers
    change i < 10 at hi
    omega

def LocalSlot (a : Invocation) (v : Address) :=
  (frameBase a.b).toNat+112 ≤ v.toNat

theorem requestLocal (e : Loaded load a) :
    LocalSlot a (a.b.allocRequest .linuxRV) ∧ LocalSlot a (a.b.allocRequest .linuxRV+8) := by
  unfold LocalSlot
  rw [e.geometry.request.2.1,e.geometry.output.2.1,frame_eq _]
  rw [show Geometry.requestAt .linuxRV = 112 by rfl,
    show Geometry.outputAt .linuxRV = 120 by rfl]
  omega

theorem Bank.store {m : Bytes} (e : Loaded load a) (b : Bank a m)
    {v : Address} (localSlot : LocalSlot a v) (w : Address) :
    Bank a (written m v w) := by
  apply b.keep e
  intro z slot
  apply wordPreserved
  unfold SavedSlot at slot
  unfold LocalSlot at localSlot
  omega

theorem staging (e : Loaded load a) {m : Bytes} (h : View a.b m (original a)) :
    Staged .linuxRV a.b (written m (a.b.allocRequest .linuxRV) 4080) a.x.arena := by
  obtain ⟨v⟩ := e.input.valid
  refine ⟨?_,?_,wordWritten _ _ _⟩
  · rw [e.input.extent];exact ⟨v.heap⟩
  · exact ((h.stack e.geometry (Geometry.inStack e.geometry.request.1) 4080).inputs e.geometry e.input).1

end Quic.CryptoOut.RISCV64
