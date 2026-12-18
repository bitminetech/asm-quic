import Proofs.QuicOnResetStreamX86LimitChild
import Proofs.QuicOnResetStreamLimitStores


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem Limited.bytes_eq (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0)
    (d : Limited a s t) :
    bytes t.mem = limitBytes (limitKey a.input os.profile) (bytes s.mem) := by
  rw [d.memory]
  unfold Quic.RxLimits.X86_64.modifiedMemory limitBytes
  dsimp only
  have w0 (m : Mem) (v : Address) := store8_bytes m (RxLimits.address (limitKey a.input os.profile).buffers.stream 320) v (streamCell a.input e.geometry nz 320 (by decide)).fit
  have w1 (m : Mem) (v : Address) := store8_bytes m (RxLimits.address (limitKey a.input os.profile).buffers.connection 2136) v (ownerCell a.input e.geometry nz 2136 (by decide)).fit
  have w2 (m : Mem) (v : Address) := store8_bytes m (RxLimits.address (limitKey a.input os.profile).buffers.stream 328) v (streamCell a.input e.geometry nz 328 (by decide)).fit
  have w3 (m : Mem) (v : Address) := store8_bytes m (limitKey a.input os.profile).buffers.output v (subvalid e.geometry.answer e.geometry.answerWords.1)
  split <;> split <;> simp only [w0,w1,w2,w3]

end Quic.OnResetStream.X86_64
