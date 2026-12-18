import Proofs.QuicRecordSentRISCV64PackSlot

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem lenPos (b : Buffers) :
    frameBase b + 120 = b.length .linuxRV := by
  rw [Geometry.length_eq]
  rfl

theorem lengthSpill (e : Loaded load a) {m : Bytes}
    (spill : Spill (saveBase (buffers a)) (saved a) m) (v : Address) :
    Spill (saveBase (buffers a)) (saved a) (written m (a.b.length .linuxRV) v) := by
  apply spill.keep
  intro j hj
  apply wordPreserved
  rw [save_address e j hj]
  have loc := e.geometry.length.2.1
  change j < 13 at hj
  rw [show saveBase (buffers a) = a.b.fp .linuxRV by rfl]
  rw [show Geometry.lengthAt .linuxRV = 120 by rfl] at loc
  omega

theorem lengthEffects (e : Loaded load a) {m n o : Bytes}
    (v : View a.b m o) (sp : Spill (saveBase (buffers a)) (saved a) m)
    {w} (store : n = written m (a.b.length .linuxRV) w) :
    View a.b n o ∧ Spill (saveBase (buffers a)) (saved a) n ∧
    wordAt n (a.b.length .linuxRV) = w := by
  subst n
  exact ⟨v.stack e.geometry (Geometry.inStack e.geometry.length.1) w,lengthSpill e sp w,wordWritten _ _ _⟩

end Quic.RecordSent.RISCV64
