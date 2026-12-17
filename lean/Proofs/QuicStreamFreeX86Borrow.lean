import Proofs.QuicStreamFreeX86Window
import Proofs.QuicStreamFreeBorrow
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure LookupReady (a : Invocation os) (s : Cpu)
    (base ret table arg val idx : Address) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = base
  link : s.mem.readSize .q s.regs.rsp = ret
  sp : s.regs.rsp = (buffers a).sp - 128
  df : s.flags.df = false
  state : s.regs.r15 = (buffers a).state
  arg0 : s.regs.rdi = table
  arg1 : s.regs.rsi = arg
  arg2 : s.regs.rdx = outputCell (buffers a)
  tableWord : s.mem.readSize .q table = val
  indexWord : s.mem.readSize .q arg = idx

theorem lookup_stack (e : Loaded load a) :
    (((buffers a).sp - 128)).toNat % 16 = 8 := by
  have lo := e.geometry.stackNonWrapping
  rw [(sizes os (buffers a)).stack] at lo
  have h : (buffers a).sp.toNat % 16 = 8 := e.stackAligned
  bv_omega

end Quic.StreamFree.X86_64
