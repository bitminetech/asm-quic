import Expected.QuicOnAckSampleArgs

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (subvalid)
open Quic.RTTSample (Apart AlignedExtent connectionSize)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {p : Profile} {b : Buffers}

theorem Geometry.sampleState (g : Geometry p b) : AlignedExtent b.connection connectionSize :=
  ⟨by simpa using g.connAligned (d := 0) (by decide) (by decide),subvalid g.state g.connRegion⟩

theorem Geometry.sampleClock (g : Geometry p b) : AlignedExtent b.clock 8 :=
  ⟨g.clockAligned,subvalid g.state g.clockAccess⟩

theorem Geometry.clockApart (g : Geometry p b) :
    Apart b.connection connectionSize b.clock 8 := by
  intro i hi j hj eq
  have left := offset_nat g.sampleState.2 (d := i) (w := 1) hi (by decide)
  have right := offset_nat g.sampleClock.2 (d := j) (w := 1) hj (by decide)
  have time : b.clock.toNat = b.arena.toNat + 208 :=
    offset_nat g.state (d := 208) (w := 8) (by change 208+8 ≤ b.extent;have := g.conn;omega) (by decide)
  have := g.connection_nat
  have := g.fixed
  change (b.connection + BitVec.ofNat 64 i).toNat = b.connection.toNat+i at left
  change (b.clock + BitVec.ofNat 64 j).toNat = b.clock.toNat+j at right
  rw [eq] at left
  omega

end Quic.OnAck.Registered
