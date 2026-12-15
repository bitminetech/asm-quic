import Proofs.QuicStreamLostARM64Link
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

def RequestOK (c : Call os) (s : State) :=
  RangesAdd.requestAt (bytes s.mem) (c.d.b.arg os.profile).toNat = StreamLost.lostRange c.d.s c.d.q

theorem packetOK (c : Call os) (s : State) :
    RequestOK c (spill c (spill c (spill c s 96 c.d.start) 104 c.d.q.stop) 112 4) := by
  unfold RequestOK
  rw [spillView c _ (packet16 os),spillView c _ (packet8 os),spillView c _ (packet0 os)]
  have a : argumentOffset os.profile = 96 := by cases os <;> rfl
  have pack := c.d.packet (bytes s.mem)
  unfold Data.pack Data.cursor at pack
  rw [a] at pack
  exact pack

end Quic.StreamLoss.ARM64
