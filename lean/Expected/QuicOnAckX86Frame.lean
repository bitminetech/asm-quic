import Expected.QuicOnAckStack
import Expected.QuicOnAckX86Platform
import Expected.QuicStreamAdvanceX86Memory
import Expected.QuicStreamFreeView
import Expected.QuicTPWriteX86Platform

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

abbrev buffers {os : OS} (a : Invocation os) := a.b

variable {os : OS} {a : Invocation os} {s t : Cpu}

def Framed (a : Invocation os) (s : Cpu) :=
  MemoryFrame (Writable os.profile (buffers a)) a.initial.mem s.mem

end Quic.OnAck.X86_64
