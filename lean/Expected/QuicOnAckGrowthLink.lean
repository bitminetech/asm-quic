import Expected.QuicCCAckedRFCContract
import Expected.QuicOnAckDetectLink
import Expected.QuicOnAckSampleLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written wordAt)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {p : Profile} {b : Buffers}

def growthPtr (b : Buffers) := b.connection + 2232
def sentPtr (p : Profile) (b : Buffers) := detectArg p b
def sizePtr (p : Profile) (b : Buffers) := cell p b (detectArgOffset p+8)

def underusedSlot : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 32
  | .linuxRV => 144
  | _ => 64

def underusedPtr (p : Profile) (b : Buffers) := cell p b (underusedSlot p)

def unmark (m : Bytes) (v : Address) (row : Receipt) := written m (v+16) (row.info &&& 0xfffffffff7ffffff)

def packetRow (m : Bytes) (v : Address) : Receipt :=
  ⟨wordAt m v,wordAt m (v+8),wordAt m (v+16)⟩

end Quic.OnAck.Registered
