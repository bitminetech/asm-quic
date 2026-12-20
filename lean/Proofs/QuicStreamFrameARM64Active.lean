import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64CheckSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


structure Active (a : Invocation os) (t : Arm64.State) (off : Nat) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + BitVec.ofNat 64 off
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial)
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  output : reg t 21 = a.b.output
  report : reg t 25 = a.b.report
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

theorem AfterGate.start (h : AfterGate a s) : Active a s 100 :=
  ⟨h.frame,h.pc,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.vectors,h.platform⟩

end Quic.StreamFrame.ARM64
