import Proofs.QuicOnLossTimerRISCV64SpaceChild
import Expected.QuicOnLossTimerRISCV64SpaceEnv
import Proofs.QuicOnLossTimerLookup
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {k : Lookup} {x : Address}

structure SpaceStart (a : Invocation) (k : Lookup) (x : Address) (s : RAMMachine) : Prop where
  framed : Framed a s
  valid : Space.Registered.validIndex x
  pc : s.regs.get? .PC = some (a.b.child .space)
  link : s.regs.get? .x1 = some (a.b.resume .linuxRV k.index)
  sp : s.regs.get? .x2 = some (a.b.fp .linuxRV)
  arg : s.regs.get? .x10 = some (a.b.pnInput .linuxRV)
  out : s.regs.get? .x11 = some (a.b.pnOutput .linuxRV)
  index : mappedBytes (mapping a s) (a.b.pnInput .linuxRV) 8 = x

end Quic.OnLossTimer.RISCV64
