import Proofs.QuicStreamFreeARM64Window
import Proofs.QuicStreamFreeBorrow
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure LookupReady (a : Invocation os) (s : State)
    (base ret table arg val idx : Address) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = base
  link : reg s 30 = ret
  sp : s.sp = frameBase (buffers a)
  state : reg s 27 = (buffers a).state
  arg0 : reg s 0 = table
  arg1 : reg s 1 = arg
  arg2 : reg s 2 = outputCell (buffers a)
  tableWord : s.mem.read64 table = val
  indexWord : s.mem.read64 arg = idx

theorem lookup_stack (e : Loaded load a) :
    (frameBase (buffers a)).toNat % 16 = 0 := by
  have lo := e.geometry.stackNonWrapping
  rw [(sizes os (buffers a)).stack] at lo
  have h : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  unfold frameBase
  bv_omega

end Quic.StreamFree.ARM64
