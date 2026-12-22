import Expected.QuicOnAckFrameSupply
import Expected.QuicRecordGoneSites
import Expected.QuicRefAckedOutcome
import Expected.QuicRefLostRouting
import Expected.QuicStreamAtContract
import Init.Data.BitVec.Bitblast
import Std.Tactic.BVDecide

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
def overlay (b : Buffers) (m t : Bytes) : Bytes := fun j =>
  if b.arena.toNat ≤ j ∧ j < b.arena.toNat + b.extent then t j else m j

def Retired (b : Buffers) (off : Nat) (m t : Bytes) :=
  ∃ initial arg, RecordGone.Same b.extent initial (arenaBytes b m) ∧
    RecordGone.request arg = ⟨b.conn,off,true⟩ ∧
    RecordGone.Result b.extent initial arg (arenaBytes b t)

end Quic.OnAck.Registered
