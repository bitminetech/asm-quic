import Proofs.QuicRecordSentRISCV64RecordRun
import Proofs.QuicRecordSentHeader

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


theorem stateWrite (e : Loaded load a) {m : Bytes} (c : Control a (placed a.b (original a) m) s)
    {v : Address} {off z : Nat} (field : Field a.b v off) (bound : z < 2^64)
    (store : bytes a t = written (bytes a s) v (BitVec.ofNat 64 z)) :
    View a.b (bytes a t) (placed a.b (original a) ((Write.mk off 8 z).apply m)) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
  obtain ⟨view,stack⟩ := field.store e.geometry c.view bound store
  exact ⟨view,c.spill.keep fun i hi => stack _ (save_cell e i hi).read⟩

theorem fieldWrite (e : Loaded load a) {v : Address} {d : Nat} (h : Field a.b v d) :
    canWrite a.b v 8 := ⟨.inr (.inr rfl),h.aligned,.inl h.hit⟩

theorem fieldRead (e : Loaded load a) {v : Address} {d : Nat} (h : Field a.b v d) :
    canRead a.b v 8 := ⟨.inr (.inr rfl),h.aligned,.inr (.inl h.hit)⟩

theorem reqRead (e : Loaded load a) {v : Address} {d : Nat} (h : RequestWord a.b v d) :
    canRead a.b v 8 := ⟨.inr (.inr rfl),h.aligned,.inl h.hit⟩

end Quic.RecordSent.RISCV64
