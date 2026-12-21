import Proofs.QuicOnAckGrowthEffect
import Proofs.QuicOnAckSentStorage

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.DetectLoss.Registered (Ring)

def growthChoice (b : Buffers) (f : Address) (r : Ring) (i : Nat) (m : Bytes) :=
  let v := slotPtr b r i
  let row := packetRow m v
  if row.info &&& 134217728 = 0 then none
  else some (growthInput b (unmark m v row) row f)

def growOne (b : Buffers) (f : Address) (r : Ring) (i : Nat) (m : Bytes) :=
  let v := slotPtr b r i
  let row := packetRow m v
  if row.info &&& 134217728 = 0 then m
  else growthEffect b (unmark m v row) row f

def growthPrefix (b : Buffers) (f : Address) (r : Ring) (initial : Bytes) : Nat → Bytes
  | 0 => initial
  | i+1 => growOne b f r i (growthPrefix b f r initial i)

variable {p : Profile} {b : Buffers} {m : Bytes} {r : Ring} {i n : Nat} {f : Address}

theorem RingView.current (view : RingView b m r n) (g : Geometry p b) (ok : i < n) :
    RowData b m (slotPtr b r i) (packetRow m (slotPtr b r i)) :=
  ⟨view.block g ok,rfl,rfl,rfl⟩

theorem keepOutside {v : Address} {j : Nat} (x : Address)
    (away : ¬ (v.toNat ≤ b.arena.toNat+j ∧ b.arena.toNat+j < v.toNat+8)) :
    arenaBytes b (written m v x) j = arenaBytes b m j := if_neg away

theorem RingView.grow (view : RingView b m r n) (g : Geometry p b) (ok : i < n) (f : Address) :
    RingView b (growOne b f r i m) r n := by
  let v := slotPtr b r i
  let row := packetRow m v
  have endAt := (view.inside ok).2
  have pos : (v+16).toNat = b.arena.toNat+(r.slot i+16) := by
    unfold v slotPtr
    rw [BitVec.add_assoc,show (16 : Address) = BitVec.ofNat 64 16 by rfl,← BitVec.ofNat_add]
    exact offset_nat g.state (w := 8) (by change _ + 8 ≤ b.extent;omega) (by decide)
  have ptr : (growthPtr b).toNat = b.arena.toNat+(b.conn+2232) := by
    unfold growthPtr Buffers.connection
    rw [BitVec.add_assoc,show (2232 : Address) = BitVec.ofNat 64 2232 by rfl,← BitVec.ofNat_add]
    exact offset_nat g.state (w := 8) (by change _ + 8 ≤ b.extent;have := g.conn;omega) (by decide)
  have := view.afterConn (by omega)
  have := (view.positionBounds ok).1
  apply ringTransport g view
  intro j lo hi
  have apart : ¬ ((v+16).toNat ≤ b.arena.toNat+j ∧ b.arena.toNat+j < (v+16).toNat+8) := by omega
  have away : ¬ ((growthPtr b).toNat ≤ b.arena.toNat+j ∧ b.arena.toNat+j < (growthPtr b).toNat+8) := by omega
  have kept : arenaBytes b (unmark m v row) j = arenaBytes b m j := if_neg apart
  change arenaBytes b (if row.info &&& 134217728 = 0 then m else growthEffect b (unmark m v row) row f) j = _
  split
  · rfl
  unfold growthEffect GrowthInput.apply
  split
  · split
    · exact (keepOutside _ away).trans kept
    · exact kept
  exact kept

theorem RingView.prefix (view : RingView b m r n) (g : Geometry p b) (ok : i ≤ n) (f : Address) :
    RingView b (growthPrefix b f r m i) r n := by
  induction i with
  | zero => exact view
  | succ i ih => exact (ih (by omega)).grow g ok f

end Quic.OnAck.Registered
