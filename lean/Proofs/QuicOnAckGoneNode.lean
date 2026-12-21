import Proofs.QuicOnAckRingView
import Proofs.QuicOnAckGonePerm
import Proofs.QuicOnAckBatchMark
import Expected.QuicRecordGoneResident

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.DetectLoss.Registered (Ring)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.Put24.Contract (Profile)
open Quic.RecordGone (readLE Inside)

def arenaBytes (b : Buffers) (m : Bytes) : Bytes := fun i => m (b.arena.toNat+i)

structure NodeTable (b : Buffers) (m : Bytes) : Prop where
  size : readLE (arenaBytes b m) 0 8 = b.extent
  table : Inside b.extent (readLE (arenaBytes b m) 912 8) (2520 * readLE (arenaBytes b m) 920 8)
  index : ∃ i < readLE (arenaBytes b m) 920 8, b.conn = readLE (arenaBytes b m) 912 8 + 2520*i
  live : readLE (arenaBytes b m) (b.conn+4) 4 = 1

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
  {r : Ring} {i n d w : Nat}

theorem Installed.relative (h : Installed p b m t slots) (g : Geometry p b)
    (i : Nat) (hi : i < b.extent) : arenaBytes b t i = arenaBytes b m i := by
  have pos : (b.arena + BitVec.ofNat 64 i).toNat = b.arena.toNat + i :=
    offset_nat g.state (w := 1) hi (by decide)
  unfold arenaBytes
  rw [← pos]
  exact h.arena g (offset_in g.state (show Quic.HeapFree.Registered.inside b.state b.arena b.extent
    from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)

theorem Installed.relativeRead (h : Installed p b m t slots) (g : Geometry p b)
    (fit : d+w ≤ b.extent) :
    readLE (arenaBytes b t) d w = readLE (arenaBytes b m) d w :=
  Quic.StreamDropRx.readLE_agree fun j hj => h.relative g _ (by omega)

theorem Installed.node (h : Installed p b m t slots) (g : Geometry p b)
    (data : NodeTable b m) : NodeTable b t := by
  have := g.conn
  have := g.fixed
  have earlier (j : Nat) (hj : j+8 ≤ 928) := h.relativeRead (d := j) (w := 8) g (by omega)
  refine ⟨(earlier 0 (by decide)).trans data.size,?_,?_,(h.relativeRead g (by omega)).trans data.live⟩
  · rw [earlier 912 (by decide),earlier 920 (by decide)];exact data.table
  · rw [earlier 912 (by decide),earlier 920 (by decide)];exact data.index

theorem arenaWord (g : Geometry p b) (t : Bytes) (fit : d+8 ≤ b.extent) :
    readLE (arenaBytes b t) d 8 = (wordAt t (b.arena + BitVec.ofNat 64 d)).toNat := by
  rw [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Quic.StreamDropRx.readLE_bound _ _ 8),
    show (b.arena + BitVec.ofNat 64 d).toNat = b.arena.toNat+d from offset_nat g.state fit (by decide)]
  exact Quic.StreamDropRx.readLE_agree fun j _ => by simp [arenaBytes,Nat.add_assoc]

theorem Installed.nodeField (h : Installed p b m t slots) (g : Geometry p b) (d : Nat)
    (fit : d+8 ≤ 2520) :
    readLE (arenaBytes b t) (b.conn+d) 8 = (wordAt m (b.connection+BitVec.ofNat 64 d)).toNat := by
  rw [h.relativeRead g (by have := g.conn;omega),arenaWord g _ (by have := g.conn;omega),
    BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem RingView.inside (view : RingView b m r n) (ok : i < n) :
    Inside b.extent (r.slot i) 128 := by
  have := view.bounded
  have := view.fits
  have := view.aligned
  have := Nat.mod_lt (r.head+i) (show 0 < r.capacity by omega)
  unfold Inside Ring.slot
  constructor <;> omega

theorem RingView.position (view : RingView b m r n) (g : Geometry p b) (ok : i < n) :
    (BitVec.ofNat 64 (r.slot i)).toNat = r.slot i := by
  have := (view.inside ok).2
  have := g.extent
  exact Nat.mod_eq_of_lt (by omega)

end Quic.OnAck.Registered
