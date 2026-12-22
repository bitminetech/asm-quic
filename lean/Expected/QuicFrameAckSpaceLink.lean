import Expected.QuicFrameAckBranch
import Expected.QuicFrameAckWork
import Expected.QuicSpaceImages

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def spaceInOffset : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 160
  | .linuxRV => 176
  | _ => 96

def spaceIn (p : Profile) (b : Buffers) := cell p b (spaceInOffset p)
def spaceOut (p : Profile) (b : Buffers) := cell p b (spaceInOffset p+8)

inductive SpaceID where
  | initial
  | handshake
  | application

namespace SpaceID

def call (_k : SpaceID) : Call := .choose

def value : SpaceID → Address
  | .initial => 0
  | .application => 2
  | .handshake => 1

def offset : SpaceID → Address
  | .initial => 344
  | .application => 1336
  | .handshake => 840

variable {p : Profile} {b : Buffers}

end SpaceID

end Quic.FrameAck.Registered
