import Proofs.QuicFrameAckARM64DecoderRun
import Proofs.QuicFrameAckARM64CallSites
import Proofs.QuicFrameAckChange

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamAdvance.ARM64 (MemoryFrame)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000


open Quic.Slot.Registered (Obs)

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State} {j : TripleSite} {i : Nat}

theorem decoderFrame (e : Loaded l a) (d : DecoderLease a) (h : DecoderReady a s j i)
    (outside : V3.ARM64.Frame (decoderInvocation e d h) t) :
    Framed a t ∧ UnchangedExcept (j.args os.profile a.b i).result
      (bytes s.mem) (bytes t.mem) := by
  have g := e.geometry
  constructor
  · apply h.frame.extend
    refine ⟨?_,outside.2.1,outside.2.2⟩
    intro v no
    exact outside.1 v (fun hit => no (j.resultAccess (i := i) g hit).1)
  · intro v no
    change Quic.StreamAdvance.ARM64.bytes t.mem v.toNat = Quic.StreamAdvance.ARM64.bytes s.mem v.toNat
    rw [Quic.StreamAdvance.ARM64.bytes_address,Quic.StreamAdvance.ARM64.bytes_address]
    exact congrArg UInt8.ofBitVec (outside.1 v no)

end Quic.FrameAck.ARM64
