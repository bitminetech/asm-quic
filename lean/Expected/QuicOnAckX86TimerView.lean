import Expected.QuicOnAckCost
import Expected.QuicOnAckPeerCheck
import Expected.QuicOnAckX86ABI
import Expected.QuicOnAckX86Invoke
import Expected.QuicOnAckX86SpaceCall
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {a : Invocation os} {s t : Cpu}

structure TimerStart (a : Invocation os) (s : Cpu) : Prop where
  writes : Framed a s
  pc : s.rip = a.b.child .timer
  link : s.mem.readSize .q s.regs.rsp = resume a.b .timer
  sp : s.regs.rsp = childSP os.profile a.b
  running : s.ms = none
  clear : s.flags.df = false
  conn : s.regs.rdi = a.b.connection
  now : s.regs.rsi = a.b.clock

end Quic.OnAck.X86_64
