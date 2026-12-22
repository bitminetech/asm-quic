import Expected.QuicFrameAckARM64DecoderRun
import Expected.QuicFrameAckARM64Invoke
import Expected.QuicFrameAckARM64SpaceCall
import Expected.QuicFrameAckSpaceLink

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {k : SpaceID}

def pnKey (p : Profile) (b : Buffers) (k : SpaceID) : Space.Registered.Public :=
  ⟨b.child .space,spaceIn p b,spaceOut p b,childSP p b,resume b k.call⟩

def pnTrace (p : Profile) (b : Buffers) (k : SpaceID) :=
  Space.Registered.trace p (pnKey p b k)

end Quic.FrameAck.ARM64
