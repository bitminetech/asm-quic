import Expected.QuicOnAckRound

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
def receivedAt (b : Buffers) (u : Bytes) := wordAt u b.clock

variable {b : Buffers} {p : Profile}

theorem Geometry.clockAccess (g : Geometry p b) : inside b.state b.clock 8 := by
  have loc : b.clock.toNat = b.arena.toNat + 208 :=
    Quic.HeapAlloc.Registered.offset_nat g.state (d := 208) (w := 8) (by have := g.conn;exact show 208+8 ≤ b.extent by omega) (by decide)
  have := g.conn
  unfold inside
  change b.arena.toNat ≤ b.clock.toNat ∧ b.clock.toNat + 8 ≤ b.arena.toNat + b.extent
  omega

theorem Geometry.clockAligned (g : Geometry p b) : b.clock.toNat % 8 = 0 := by
  have loc : b.clock.toNat = b.arena.toNat + 208 :=
    Quic.HeapAlloc.Registered.offset_nat g.state (d := 208) (w := 8) (by have := g.conn;exact show 208+8 ≤ b.extent by omega) (by decide)
  have := g.aligned b.arena (by simp)
  omega

end Quic.OnAck.Registered
