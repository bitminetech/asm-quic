import Expected.QuicOnAckARM64Platform
import Expected.QuicOnAckStack
import Expected.QuicStreamAdvanceARM64Memory
import Expected.QuicStreamFreeView
import Expected.QuicTPWriteARM64Platform

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev buffers {os : OS} (a : Invocation os) := a.b

variable {os : OS} {a : Invocation os} {s t : Arm64.State}

def Framed (a : Invocation os) (s : Arm64.State) :=
  MemoryFrame (Writable os.profile (buffers a)) a.initial.mem s.mem

end Quic.OnAck.ARM64
