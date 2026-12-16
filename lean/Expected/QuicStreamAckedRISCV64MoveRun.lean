import Expected.QuicStreamAckedRISCV64Service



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

/-- The actual nested execution, including range removal and heap release. -/
structure MoveRun (a : Invocation) (eng : Engines d (buffers a))
    (b : Bool) (s : RAMMachine)
    (i : StreamAdvance.Registered.Input (mappedBytesView a.physical s) (moveArgs a eng b s))
    (es : List Event) (t : RAMMachine) : Prop where
  layout : moveArgs a eng b s = moveLayout (buffers a) .linuxRV b
  entry : StreamAdvance.RISCV64.Ready (d.load (moveSite b)) (mover a eng b s i)
  run : StreamAdvance.RISCV64.run (d.load (moveSite b)) (mover a eng b s i) es ((mover a eng b s i),t)
  abi : StreamAdvance.RISCV64.registered.abi (d.load (moveSite b)) (mover a eng b s i) ((mover a eng b s i),t)
  calls : StreamAdvance.RISCV64.allCalls (d.load (moveSite b)) (mover a eng b s i) es t
  scope : ∀ ev ∈ es, StreamAdvance.Registered.eventAllowed .linuxRV (moveArgs a eng b s) ev
  timeBound : es.length ≤ 768 + 2448 * a.input.offsets.length
  actions : StreamAdvance.Registered.allActions .linuxRV (moveArgs a eng b s) es = []

end Quic.StreamAcked.RISCV64
