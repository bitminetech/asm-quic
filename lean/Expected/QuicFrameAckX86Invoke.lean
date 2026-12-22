import Expected.QuicFrameAckDecoderLink
import Expected.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

def callOffset : Call → Nat
  | .header => 94
  | .choose => 138
  | .first => 295
  | .extra => 476
  | .ecn => 648
  | .recover => 713

def resume (b : Buffers) (j : Call) := b.entry + BitVec.ofNat 64 (callOffset j + 5)

def callEvent (p : Profile) (b : Buffers) (j : Call) : Event :=
  ⟨b.entry + BitVec.ofNat 64 (callOffset j),5,[(.write,b.fp p-8,8)]⟩

end Quic.FrameAck.X86_64
