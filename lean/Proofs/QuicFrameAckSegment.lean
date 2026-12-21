import Proofs.QuicFrameAckSingleReply
import Proofs.QuicFrameAckAccess

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.Vget (relativeAddress)

inductive ReadKind where
  | first
  | extra
  deriving DecidableEq

def capacity : ReadKind → Nat
  | .first => 8
  | .extra => 16

def window (k : ReadKind) (wire : Wire) := wire.take (capacity k)

/-- The decoder compares the one-past pointer as an unsigned machine word. -/
def EndValid (b : Buffers) := b.packet.toNat + b.stop < 2^64

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur last : Address} {wire : Wire}
  {i n : Nat} {k : ReadKind} {xs ys : Slots}

theorem receiveEnd {base : Address} (pos : b.packet = base + 224)
    (extent : base.toNat + 2000 ≤ 2^64) (stop : b.stop ≤ 1504) : EndValid b := by
  have eq : b.packet.toNat = base.toNat + 224 := by
    rw [pos]
    exact Copy.address_toNat base 224 (by omega)
  unfold EndValid
  omega

structure Segment (b : Buffers) (m : Bytes) (cur last : Address) (wire : Wire) : Prop where
  lower : b.packet.toNat ≤ cur.toNat
  upper : last.toNat = b.packet.toNat + b.stop
  size : cur.toNat + wire.length = last.toNat
  data : ∀ i (hi : i < wire.length), m (relativeAddress cur i).toNat = wire[i]

theorem segment (g : Geometry p b) (ok : EndValid b) (le : n ≤ b.stop)
    (eq : bytesAt b m n = wire) :
    Segment b m (relativeAddress b.packet n) (relativeAddress b.packet b.stop) wire := by
  unfold EndValid at ok
  subst wire
  have lo : (relativeAddress b.packet n).toNat = b.packet.toNat + n :=
    Copy.address_toNat _ _ (by omega)
  have hi : (relativeAddress b.packet b.stop).toNat = b.packet.toNat + b.stop :=
    Copy.address_toNat _ _ ok
  refine ⟨by omega,hi,by rw [bytesAt_length g];omega,?_⟩
  intro j hj
  simp only [bytesAt,Vget.wireBytes,List.getElem_map,List.getElem_range]
  rfl

theorem Segment.done (h : Segment b m cur last wire) :
    last.toNat ≤ cur.toNat ↔ wire.length = 0 := by
  have := h.size
  omega

theorem Segment.distance (h : Segment b m cur last wire) :
    last - cur = BitVec.ofNat 64 wire.length := by
  have eq : cur + BitVec.ofNat 64 wire.length = last := by
    apply BitVec.eq_of_toNat_eq
    have bound := h.size
    exact (Quic.Copy.address_toNat cur wire.length (by omega)).trans bound
  rw [← eq,BitVec.add_comm,BitVec.add_sub_cancel]

theorem Segment.address (h : Segment b m cur last wire) (hi : i < (window k wire).length) :
    inside b.input (relativeAddress cur i) 1 ∧
    m (relativeAddress cur i).toNat = (window k wire)[i] := by
  have bound := h.size
  have lower := h.lower
  have upper := h.upper
  have small : i < wire.length := by simp only [window,List.length_take] at hi;omega
  have pos : (relativeAddress cur i).toNat = cur.toNat + i :=
    Quic.Copy.address_toNat _ _ (by omega)
  exact ⟨by simp only [inside,Buffers.input,pos];omega,by simp only [window,List.getElem_take,h.data i small]⟩

theorem Segment.transfer (h : Segment b m cur last wire) (g : Geometry p b)
    (w : Working p b m t xs ys) : Segment b t cur last wire := by
  refine ⟨h.lower,h.upper,h.size,?_⟩
  intro i hi
  have bound := h.size
  have lower := h.lower
  have upper := h.upper
  have pos : (relativeAddress cur i).toNat = cur.toNat + i :=
    Quic.Copy.address_toNat _ _ (by omega)
  have hit : b.input.Contains (relativeAddress cur i) := by
    simp only [Region.Contains,Buffers.input,pos];omega
  rw [w.fixed _ (g.protectedRead (by simp) hit),h.data i hi]

theorem window_le (k : ReadKind) (wire : Wire) : (window k wire).length ≤ 16 := by
  cases k <;> simp only [window,capacity,List.length_take] <;> omega

theorem Geometry.byteAccess (g : Geometry p b) (hi : i < (window k wire).length) :
    writes p b (relativeAddress (b.slot p) i) 1 := by
  have := window_le k wire
  exact .inr (.inr (.inr (g.slot_part (by omega) (by omega)).1))

theorem Segment.byteAccess (h : Segment b m cur last wire) (hi : i < (window k wire).length) :
    reads p b (relativeAddress cur i) 1 :=
  .inr (.inr (.inl (h.address hi).1))

theorem nextIndex (hi : i < (window k wire).length) :
    let n := (window k wire).length
    BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) ∧
    ((BitVec.ofNat 64 i + 1).toNat < (BitVec.ofNat 64 n).toNat ↔ i+1 < n) := by
  have := window_le k wire
  have step : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  dsimp only
  rw [step,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show (window k wire).length < 2^64 by omega)]
  exact ⟨rfl,Iff.rfl⟩

end Quic.FrameAck.Registered
