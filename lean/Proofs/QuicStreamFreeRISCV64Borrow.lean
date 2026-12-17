import Proofs.QuicStreamFreeRISCV64Window
import Proofs.QuicStreamFreeBorrow
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure LookupReady (a : Invocation) (s : RAMMachine)
    (base ret table arg val idx : Address) : Prop where
  frame : Framed a s
  pc : s.regs.get? .PC = some base
  link : s.regs.get? .x1 = some ret
  sp : s.regs.get? .x2 = some (frameBase (buffers a))
  state : s.regs.get? .x25 = some (buffers a).state
  arg0 : s.regs.get? .x10 = some table
  arg1 : s.regs.get? .x11 = some arg
  arg2 : s.regs.get? .x12 = some (outputCell (buffers a))
  tableWord : mappedBytes (mapping a s) table 8 = val
  indexWord : mappedBytes (mapping a s) arg 8 = idx

theorem lookup_stack (e : Loaded load a) :
    (frameBase (buffers a)).toNat % 16 = 0 := by
  have lo := e.geometry.stackNonWrapping
  rw [(sizes (buffers a)).stack] at lo
  have h : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
  unfold frameBase
  bv_omega

end Quic.StreamFree.RISCV64
