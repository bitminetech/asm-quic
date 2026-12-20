import Proofs.QuicFramesOutOffsets
import Proofs.QuicFramesOutARM64InputSites

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s t : Arm64.State}
variable {i j n : Nat}

structure Active (a : Invocation os) (t : Arm64.State) (i n : Nat) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + BitVec.ofNat 64 i
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  packet : reg t 23 = a.b.packet
  connection : reg t 19 = a.b.connection
  cursor : reg t 21 = a.b.atByte n
  limit : reg t 22 = a.b.limit
  start : reg t 24 = a.b.cursor
  report : reg t 25 = a.b.report
  sprec : reg t 26 = a.b.sprec
  space : reg t 20 = BitVec.ofNat 64 a.b.space
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def dataSlots (a : Invocation os) := saved a.initial

end Quic.FramesOut.ARM64
