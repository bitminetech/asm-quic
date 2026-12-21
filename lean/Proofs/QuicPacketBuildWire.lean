import Proofs.QuicPacketBuildRecord
import Proofs.QuicStreamFramePlaced

namespace Quic.PacketBuild.Registered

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

theorem Geometry.stateWire (g : Geometry p b) : b.state.Disjoint b.wire :=
  fun v hs hw => (List.pairwise_cons.mp g.apart).1 b.datagram (by simp) v hs (submem (Geometry.wirePart b) hw)

theorem Geometry.recordWire (g : Geometry p b) : b.record.Disjoint b.wire :=
  fun v hr hw => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 b.datagram (by simp) v hr (submem (Geometry.wirePart b) hw)

theorem Geometry.recordStack (g : Geometry p b) : b.record.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)

theorem Geometry.wireStack (g : Geometry p b) : b.wire.Disjoint (b.stack p) :=
  fun v hw => (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).2).1 _ (by simp) v (submem (Geometry.wirePart b) hw)

theorem byteAddr (b : Buffers) (n : Nat) :
    b.atByte n = address b.output (b.start+n) := by
  simp only [Buffers.atByte,Buffers.cursor,address,BitVec.add_assoc,BitVec.ofNat_add]

theorem Geometry.atByteHit (g : Geometry p b) (fit : b.start + n < 1184) :
    b.wire.Contains (b.atByte n) := by
  rw [byteAddr]
  exact offset_in g.wire (a := b.output) (w := 1184) ⟨Nat.le_refl _,Nat.le_refl _⟩ fit

theorem Geometry.atByteNat (g : Geometry p b) (fit : b.start + n ≤ 1184) :
    (b.atByte n).toNat = b.output.toNat + (b.start+n) := by
  rw [byteAddr]
  exact offset_nat (r := ⟨b.output,1200⟩) g.tag (d := b.start+n) (w := 1) (by change _ ≤ 1200;omega) (by decide)

theorem atByte_add (b : Buffers) (n d : Nat) :
    address (b.atByte n) d = b.atByte (n+d) :=
  address_add _ _ _

theorem atByte_next (b : Buffers) (n : Nat) :
    b.atByte n + 1 = b.atByte (n+1) :=
  atByte_add b n 1

theorem Geometry.wireByte (g : Geometry p b) (fit : b.start + n < 1184) :
    inside b.wire (b.atByte n) 1 := by
  rw [byteAddr]
  exact inside_offset g.wire (d := b.start+n) fit (by decide)

theorem Geometry.atByteBound (g : Geometry p b) (fit : b.start + n + i ≤ 1184) :
    (b.atByte n).toNat + i ≤ 2^64 := by
  rw [g.atByteNat (by omega)]
  have := g.tag
  omega

theorem Geometry.atByteWrite (g : Geometry p b) (fit : b.start + n < 1184) :
    writes p b (b.atByte n) 1 :=
  .inr (.inr (.inl (g.wireByte fit)))

theorem Geometry.outsideWire (g : Geometry p b)
    (fit : b.start + n + xs.length ≤ 1184) (put : Placed t u (b.atByte n) xs)
    (v : Address) (outside : ¬ b.wire.Contains v) : u v.toNat = t v.toNat := by
  apply put.kept
  rw [g.atByteNat (by omega)]
  simp only [Region.Contains,Buffers.wire] at outside
  omega

theorem Installed.wire (bank : Installed p b m t slots) (g : Geometry p b)
    {v : Address} (hit : b.wire.Contains v) : t v.toNat = m v.toNat :=
  bank.outside v (fun w => g.wireStack v hit (submem (Geometry.scratchStack p b) w))

/-- Factor a wire update through the scheduler's scratch space. The new
    external byte view keeps every private stack byte at its old value. -/
theorem Installed.placed (bank : Installed p b m t slots) (g : Geometry p b)
    (fit : b.start + n + xs.length ≤ 1184) (put : Placed t u (b.atByte n) xs) :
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
    (fit : b.start + n + (xs.length + ys.length) ≤ 1184) :
    Placed m u (b.atByte n) (xs ++ ys) :=
  first.append (by rw [atByte_add];exact second) (g.atByteBound fit)

theorem stepRemaining (n : Nat) :
    BitVec.ofNat 64 (n+1) - 1 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

end Quic.PacketBuild.Registered
