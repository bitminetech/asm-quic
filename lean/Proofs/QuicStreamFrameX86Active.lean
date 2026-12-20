import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86CheckSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


structure Active (a : Invocation os) (t : Cpu) (off : Nat) : Prop where
  frame : Framed a t
  pc : t.rip = a.b.entry + BitVec.ofNat 64 off
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial)
  sp : t.regs.rsp = a.b.fp os.profile
  arena : t.regs.r15 = a.b.arena
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  output : t.regs.r12 = a.b.output
  report : t.regs.r14 = a.b.report
  live : t.ms = none
  direction : t.flags.df = false
  ambient : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial

theorem AfterGate.start (h : AfterGate a s) : Active a s 74 :=
  ⟨h.frame,h.pc,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,h.live,h.direction,h.ambient⟩

end Quic.StreamFrame.X86_64
