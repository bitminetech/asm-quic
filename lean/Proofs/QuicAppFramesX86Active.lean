import Proofs.QuicAppFramesReport
import Proofs.QuicAppFramesX86ReportSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
  packet : t.regs.r14 = a.b.packet
  connection : t.regs.rbx = a.b.connection
  cursor : t.regs.r12 = a.b.atByte n
  limit : t.regs.r13 = a.b.atByte a.b.q.room
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

def dataSlots (a : Invocation os) :=
  (112,a.b.gate.spaceFlags.toBitVec) :: (104,a.b.cursor) :: (96,a.b.report) :: saved a.initial

end Quic.AppFrames.X86_64
