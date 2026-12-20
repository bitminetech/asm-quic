import Proofs.QuicAppFramesGateContext
import Proofs.QuicAppFramesRISCV64Prepare
import Proofs.QuicAppFramesRISCV64Invoke

noncomputable section
namespace Quic.AppFrames.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

structure LiveGate (a : Invocation) (t : RAMMachine) (ctx : GateContext) : Prop where
  pc : t.regs.get? .PC = some (a.b.child .admission)
  frame : CallFrame a t
  returning : t.regs.get? .x1 = some (resume a.b (gateCall ctx.c))
  bank : Installed .linuxRV a.b ctx.before (bytes a t)
    ((160,ctx.c.need.toBitVec)::controlSlots a)
  values : GateValues a.b ctx.before ctx.gate
  outside : ∀ v : Address, untouched .linuxRV a.b v → ctx.before v.toNat = bytes a a.initial v.toNat
  sp : HasWord t 2 (childSP .linuxRV a.b)
  arena : HasWord t 25 (a.b.arena)
  packet : HasWord t 21 (a.b.packet)
  connection : HasWord t 9 (a.b.connection)
  cursor : HasWord t 19 (a.b.atByte ctx.n)
  limit : HasWord t 20 (a.b.atByte a.b.q.room)
  report : HasWord t 26 (a.b.report)
  space : HasWord t 24 (a.b.request+8)
  start : HasWord t 27 (a.b.cursor)
  arg0 : HasWord t 10 (a.b.connection)
  arg1 : HasWord t 11 (a.b.packet + 40)
  arg2 : HasWord t 12 (gateSpace .linuxRV a.b)
  arg3 : HasWord t 13 (localPtr .linuxRV a.b 48)
  arg4 : HasWord t 14 (localPtr .linuxRV a.b 56)
  sequence : ctx.c = .retire → HasWord t 22 a.b.q.sequence.toBitVec

end Quic.AppFrames.RISCV64
