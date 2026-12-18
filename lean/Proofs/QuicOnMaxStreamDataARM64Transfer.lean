import Proofs.QuicOnMaxStreamDataARM64Control
import Proofs.QuicOnMaxStreamDataSaving

namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (offset_in)
variable {m out : Bytes} {v w : Address} {d n : Nat}

theorem store_at (e : Loaded load a) (f : Framed a s)
    (ok : inside (buffers a).arena v 8 ∨ inside ((buffers a).scratch os.profile) v 8)
    (store : t.mem = s.mem.write64 v w) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) v w := by
  have fit : v.toNat + 8 ≤ 2^64 :=
    ok.elim (fun x => subvalid e.geometry.state x) (fun x => subvalid e.geometry.scratch x)
  exact ⟨Framed.word e f ok store, by rw [store]; exact store8_bytes _ _ _ fit⟩

end Quic.OnMaxStreamData.ARM64
