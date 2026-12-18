import Proofs.QuicOnStreamWriteX86Gate
import Proofs.QuicOnStreamWriteLimits

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem reset_pc (e : Loaded load a) : canonical (a.b.entry + 253) = true :=
  (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
    e.geometry.site (d := 253) (by rw [size];decide)⟩).2


end Quic.OnStreamWrite.X86_64
