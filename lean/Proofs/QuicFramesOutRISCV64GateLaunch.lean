import Proofs.QuicFramesOutGateContext
import Proofs.QuicFramesOutRISCV64AckBound

noncomputable section
namespace Quic.FramesOut.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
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
    ((192,ctx.c.need.toBitVec)::dataSlots a)
  values : GateValues a.b ctx.before ctx.gate
  outside : ∀ v : Address, untouched .linuxRV a.b v → ctx.before v.toNat = bytes a a.initial v.toNat
  sp : HasWord t 2 (childSP .linuxRV a.b)
  arg0 : HasWord t 10 (a.b.connection)
  arg1 : HasWord t 11 (a.b.packet + 40)
  arg2 : HasWord t 12 (gateSpace .linuxRV a.b)
  arg3 : HasWord t 13 (localPtr .linuxRV a.b 48)
  arg4 : HasWord t 14 (localPtr .linuxRV a.b 56)

end Quic.FramesOut.RISCV64
