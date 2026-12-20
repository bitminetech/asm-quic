import Proofs.QuicFramesOutOffsets
import Proofs.QuicFramesOutX86InputSites

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s t : Cpu}
variable {i j n : Nat}

structure Active (a : Invocation os) (t : Cpu) (i n : Nat) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 i
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  sprec : t.regs.r14 = a.b.sprec
  space : t.regs.rbp = BitVec.ofNat 64 a.b.space
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.atByte n
  limit : t.regs.r13 = a.b.limit
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def dataSlots (a : Invocation os) :=
  (16,a.b.report) :: (8,a.b.cursor) :: (0,a.b.packet) :: saved a.initial

end Quic.FramesOut.X86_64
