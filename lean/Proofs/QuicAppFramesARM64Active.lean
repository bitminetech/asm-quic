import Proofs.QuicAppFramesReport
import Proofs.QuicAppFramesARM64ReportSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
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
  limit : reg t 22 = a.b.atByte a.b.q.room
  start : reg t 25 = a.b.cursor
  report : reg t 28 = a.b.report
  space : reg t 26 = a.b.request+8
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def dataSlots (a : Invocation os) := saved a.initial

end Quic.AppFrames.ARM64
