import Proofs.QuicStreamOutAdmission
import Proofs.QuicStreamFramePlaced

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (submem subvalid wordAt)
open Quic.StreamFrame.Registered (Placed ByteWrite address_add)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {n i : Nat} {m t u : Bytes}
    {slots : List (Nat × Address)} {xs ys : List UInt8}

theorem atByte_add (b : Buffers) (n d : Nat) :
    address (b.atByte n) d = b.atByte (n+d) :=
  address_add _ _ _

theorem atByte_next (b : Buffers) (n : Nat) :
    b.atByte n + 1 = b.atByte (n+1) :=
  atByte_add b n 1

theorem Geometry.wireStack (g : Geometry p b) : b.wire.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).2).1 _ (by simp)

theorem Geometry.wireByte (g : Geometry p b) (fit : n < b.q.room) :
    inside b.wire (b.atByte n) 1 := by
  change inside b.wire (address (address b.output b.q.skip) n) 1
  rw [address_add]
  exact inside_offset g.wire (d := b.q.skip+n)
    (by change _ ≤ b.q.skip + b.q.room;omega) (by decide)

theorem Geometry.atByteHit (g : Geometry p b) (fit : n < b.q.room) :
    b.wire.Contains (b.atByte n) := by
  have hit := g.wireByte fit
  exact ⟨hit.1,hit.2⟩

theorem Geometry.atByteNat (g : Geometry p b) (fit : n < b.q.room) :
    (b.atByte n).toNat = b.output.toNat + (b.q.skip+n) := by
  change (address (address b.output b.q.skip) n).toNat = _
  rw [address_add]
  exact offset_nat g.wire (d := b.q.skip+n) (w := 1)
    (by change _ ≤ b.q.skip+b.q.room;omega) (by decide)

theorem Geometry.atByteBound (g : Geometry p b) (fit : n + i ≤ b.q.room) :
    (b.atByte n).toNat + i ≤ 2^64 := by
  by_cases pos : n < b.q.room
  · rw [g.atByteNat pos]
    have : b.output.toNat + (b.q.skip+b.q.room) ≤ 2^64 := g.wire
    omega
  · have := BitVec.isLt (b.atByte n)
    omega

theorem Geometry.atByteWrite (g : Geometry p b) (fit : n < b.q.room) :
    writes p b (b.atByte n) 1 :=
  .inr (.inr (.inl (g.wireByte fit)))

theorem Geometry.outsideWire (g : Geometry p b)
    (fit : n + xs.length ≤ b.q.room) (put : Placed t u (b.atByte n) xs)
    (v : Address) (outside : ¬ b.wire.Contains v) : u v.toNat = t v.toNat := by
  apply put.kept
  by_cases pos : n < b.q.room
  · rw [g.atByteNat pos]
    simp only [Region.Contains,Buffers.wire] at outside
    omega
  · omega

theorem Installed.wire (bank : Installed p b m t slots) (g : Geometry p b)
    {v : Address} (hit : b.wire.Contains v) : t v.toNat = m v.toNat :=
  bank.outside v (fun w => g.wireStack v hit (submem (Geometry.scratchStack p b) w))

/-- Factor a wire update through the scheduler's scratch space. The new
    external byte view keeps every private stack byte at its old value. -/
theorem Installed.placed (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : n + xs.length ≤ b.q.room) (put : Placed t u (b.atByte n) xs) :
    ∃ m', Placed m m' (b.atByte n) xs ∧ Installed p b m' u slots := by
  classical
  let next : Bytes := fun i =>
    if (b.scratch p).Contains (BitVec.ofNat 64 i) then m i else u i
  have eq (v : Address) :
      next v.toNat = if (b.scratch p).Contains v then m v.toNat else u v.toNat := by
    simp only [next,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨next,⟨?_,?_⟩,?_,?_,bank.aligned⟩
  · intro i hi
    rw [eq,if_neg]
    · exact put.data i hi
    rw [atByte_add]
    exact fun hit => g.wireStack _ (g.atByteHit (by omega))
      (submem (Geometry.scratchStack _ _) hit)
  · intro v hv
    rw [eq]
    split
    · rfl
    next out => exact (put.kept v hv).trans (bank.outside v out)
  · intro v out
    rw [eq,if_neg out]
  · intro d w mem
    refine (sameWord g.scratch (bank.aligned d w mem).1 ?_).trans (bank.value d w mem)
    intro v live
    exact g.outsideWire fit put v (fun hit =>
      g.wireStack v hit (submem (Geometry.scratchStack _ _) live))

theorem placedAppend (g : Geometry p b) (first : Placed m t (b.atByte n) xs)
    (second : Placed t u (b.atByte (n+xs.length)) ys)
    (fit : n + (xs.length + ys.length) ≤ b.q.room) :
    Placed m u (b.atByte n) (xs ++ ys) :=
  first.append (by rw [atByte_add];exact second) (g.atByteBound fit)

end Quic.StreamOut.Registered
