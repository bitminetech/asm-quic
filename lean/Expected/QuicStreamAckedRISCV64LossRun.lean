import Expected.QuicStreamAckedRISCV64LossEnv
noncomputable section

namespace Quic.StreamAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

variable {l : Load .linuxRV} {d : Children l}

abbrev RetryEvent := StreamLoss.RVBody.Event

structure LossRun (a : Invocation) (recov : Recovery d (buffers a) (lossOffset a))
    (s : RAMMachine) (call : StreamLoss.RVBody.Call) (es : List RetryEvent) (t : RAMMachine) : Prop where
  entry : call.g.s = s
  physical : call.g.physical = a.physical
  footprint : call.g.footprint = a.footprint
  layout : call.g.d.b = lossBuffers a
  incoming : call.g.d.e = lossSite .linuxRV
  load : HEq call.g.d.load (d.load .retry)
  nested : HEq call.g.d.childLoad recov.nested
  execution : StreamLoss.Registered.Witness (StreamLoss.RVBody.model) call t es

end Quic.StreamAcked.RISCV64
