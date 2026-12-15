import Proofs.QuicStreamLostRISCV64Link
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

def RequestOK (c : Call) (s : RAMMachine) :=
  RangesAdd.requestAt (mappedBytesView c.g.physical s) (c.g.d.b.arg .linuxRV).toNat = StreamLost.lostRange c.g.d.s c.g.d.q

theorem packetOK (c : Call) (s : RAMMachine) :
    RequestOK c (spill c (spill c (spill c s 112 c.g.d.start) 120 c.g.d.q.stop) 128 4) := by
  unfold RequestOK
  rw [spillView c _ (packet16),spillView c _ (packet8),spillView c _ (packet0)]
  have a : argumentOffset .linuxRV = 112 := by rfl
  have pack := c.g.d.packet (mappedBytesView c.g.physical s)
  unfold Data.pack Data.cursor at pack
  rw [a] at pack
  exact pack

end Quic.StreamLoss.RVBody
