import Expected.QuicFrameAckSpaceLink
import Expected.QuicFrameAckX86DecoderRun
import Expected.QuicFrameAckX86Invoke
import Expected.QuicFrameAckX86SpaceCall

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {k : SpaceID}

def pnKey (p : Profile) (b : Buffers) (k : SpaceID) : Space.Registered.Public :=
  ⟨b.child .space,spaceIn p b,spaceOut p b,childSP p b,resume b k.call⟩

def pnTrace (p : Profile) (b : Buffers) (k : SpaceID) :=
  Space.Registered.trace p (pnKey p b k)

end Quic.FrameAck.X86_64
