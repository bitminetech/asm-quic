import Proofs.QuicOnStreamWriteX86ResetEntry
import Proofs.QuicOnStreamWriteResetMemory
import Proofs.QuicStreamResetLocalX86Total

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

variable {i : ResetInput a s} {es : List Event}

theorem reset_memory (e : Loaded load a) (k : ResetReady a s)
    (h : Quic.StreamResetLocal.X86_64.Completed a.calls.reset (resetCall a s i) es t) :
    Framed a t ∧ Spill (saveBase a.b) (saved a) (bytes t.mem) := by
  have mem : ResetFrame os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro v hv
    exact (Quic.StreamAdvance.X86_64.bytes_address _ v).trans ((congrArg UInt8.ofBitVec
      (h.memory v (fun bad => bad hv))).trans (Quic.StreamAdvance.X86_64.bytes_address _ v).symm)
  have outside (v : Address) (hv : ¬ Writable os.profile a.b v) :=
    h.memory v (fun bad => bad (reset_protected e.geometry
      ⟨fun yes => hv (.inl yes),fun yes => hv (.inr yes)⟩))
  refine ⟨k.frame.extend outside,?_⟩
  intro j hj
  have eq := saved_position e j hj
  exact (mem.stack e.geometry (save_cell e j hj).read (by unfold buffers; omega)).trans (k.spill _ hj)

end Quic.OnStreamWrite.X86_64
