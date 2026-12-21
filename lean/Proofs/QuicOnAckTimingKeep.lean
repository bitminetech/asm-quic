import Proofs.QuicOnAckTiming
import Proofs.QuicOnAckSentStorage

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (written)
open Quic.DetectLoss.Registered (Ring)

variable {p : Profile} {b : Buffers} {m : Bytes} {r : Ring} {n : Nat}

theorem Timing.earlier (t : Timing) (g : Geometry p b) (m : Bytes) (delay : Address)
    (i : Nat) (before : i < b.conn+2256) :
    arenaBytes b (t.apply b m delay) i = arenaBytes b m i := by
  cases t with
  | skip | unset | reversed => rfl
  | sample v =>
    let x := sampleInput b m v delay
    refine estimateLift written (fun _ u => arenaBytes b u i = arenaBytes b m i)
      b.connection ?_ (s := m) (m := m) rfl (decide (x.prior.first = RTTSample.unset)) x.result
    intro s u eq d ok w
    have low : 2256 ≤ d.toNat ∧ d.toNat ≤ 2288 := by
      rcases ok with rfl|rfl|rfl|rfl|rfl <;> decide
    have pos : (b.connection+d).toNat = b.arena.toNat+b.conn+d.toNat := by
      rw [BitVec.toNat_add,g.connection_nat,Nat.mod_eq_of_lt]
      have := g.conn
      have bound : b.arena.toNat+b.extent ≤ 2^64 := g.state
      omega
    refine Eq.trans ?_ eq
    exact if_neg (fun h => absurd h.1 (Nat.not_le_of_lt (show b.arena.toNat+i < (b.connection+d).toNat by omega)))

theorem Timing.preserve (t : Timing) (g : Geometry p b) (delay : Address)
    (node : NodeTable b m) (view : RingView b m r n) :
    NodeTable b (t.apply b m delay) ∧ RingView b (t.apply b m delay) r n := by
  refine ⟨?_,ringTransport g view fun j _ hi => t.earlier g m delay j (by omega)⟩
  have early (d w : Nat) (fit : d+w ≤ b.conn+2256) :
      RecordGone.readLE (arenaBytes b (t.apply b m delay)) d w = RecordGone.readLE (arenaBytes b m) d w :=
    StreamDropRx.readLE_agree fun j hj => t.earlier g m delay _ (by omega)
  refine ⟨(early 0 8 (by omega)).trans node.size,?_,?_,(early _ _ (by omega)).trans node.live⟩
  · rw [early 912 8 (by omega),early 920 8 (by omega)];exact node.table
  · rw [early 912 8 (by omega),early 920 8 (by omega)];exact node.index

end Quic.OnAck.Registered
