import Proofs.QuicFrameAckX86DecoderRun
import Proofs.QuicFrameAckX86CallSites
import Proofs.QuicFrameAckChange

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {j : TripleSite} {i : Nat}

theorem decoderFrame (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    (outside : V3.X86_64.Frame (decoderInvocation e d h) t) :
    Framed a t ∧ UnchangedExcept (j.args os.profile a.b i).result
      (bytes s.mem) (bytes t.mem) := by
  have g := e.geometry
  constructor
  · apply h.frame.extend
    intro v no
    exact outside v (fun hit => no (j.resultAccess (i := i) g hit).1)
  · intro v no
    change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address]
    exact congrArg UInt8.ofBitVec (outside v no)

end Quic.FrameAck.X86_64
