import Proofs.QuicRecordSentX86RecordRun
import Proofs.QuicRecordSentHeader

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem stateWrite (e : Loaded load a) {m : Bytes} (c : Control a (placed a.b (original a) m) s)
    {v : Address} {off z : Nat} (field : Field a.b v off) (bound : z < 2^64)
    (store : bytes t.mem = written (bytes s.mem) v (BitVec.ofNat 64 z)) :
    View a.b (bytes t.mem) (placed a.b (original a) ((Write.mk off 8 z).apply m)) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  obtain ⟨view,stack⟩ := field.store e.geometry c.view bound store
  exact ⟨view,c.spill.keep fun i hi => stack _ (save_cell e i hi).read⟩

end Quic.RecordSent.X86_64
