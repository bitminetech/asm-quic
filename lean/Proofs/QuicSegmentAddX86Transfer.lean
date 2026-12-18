import Proofs.QuicSegmentAddX86Control
import Proofs.QuicSegmentAddSaving

namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (offset_in)
variable {m out : Bytes} {v w : Address} {d n : Nat}

theorem store_at (e : Loaded load a) (f : Framed a s)
    (ok : inside (buffers a).result v 8 ∨ inside (buffers a).arena v 8 ∨ inside ((buffers a).scratch os.profile) v 8)
    (store : t.mem = s.mem.writeSize .q v w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) v w := by
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.elim (fun x => subvalid e.geometry.resultValid x) (fun z => z.elim (fun x => subvalid e.geometry.state x) (fun x => subvalid e.geometry.scratch x))
  exact ⟨Framed.word e f ok store, by rw [store]; exact store8_bytes _ _ _ fit⟩

end Quic.SegmentAdd.X86_64
