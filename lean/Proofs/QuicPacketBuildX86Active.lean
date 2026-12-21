import Proofs.QuicPacketBuildOffsets
import Proofs.QuicPacketBuildX86Invoke

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s t : Cpu}
variable {i j n : Nat}

structure Active (a : Invocation os) (t : Cpu) (i : Nat) (n : Address) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 i
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  packet : t.regs.r14 = a.b.packet
  space : t.regs.rbp = BitVec.ofNat 64 a.b.space
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = n
  output : t.regs.r13 = a.b.output
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def dataSlots (a : Invocation os) :=
  saved a.initial

end Quic.PacketBuild.X86_64
