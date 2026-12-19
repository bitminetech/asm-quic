import Proofs.QuicFrameNewCidRequest
import Expected.QuicFrameNewCidPublic

namespace Quic.FrameNewCid.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamDropRx (readLE_agree readLE_bound)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {p : Profile} {m mem : Bytes}

def slotBase (b : Buffers) := b.state + BitVec.ofNat 64 b.conn

theorem Geometry.slot_inside (g : Geometry p b) : inside b.arena (slotBase b) 2520 :=
  inside_offset (d := b.conn) (w := 2520) g.arena g.slot (by decide)

theorem Geometry.slot_pos (g : Geometry p b) :
    (slotBase b).toNat = b.state.toNat + b.conn :=
  offset_nat (d := b.conn) (w := 2520) g.arena g.slot (by decide)

theorem Geometry.slot_cell (g : Geometry p b) (d : Nat) (bound : d + 8 ≤ 2520)
    (multiple : d % 8 = 0) : LimitCell b.arena (slotBase b + BitVec.ofNat 64 d) := by
  apply limitCell g.arena g.slot_inside _ d bound multiple
  rw [g.slot_pos]
  have := g.stateAlign
  have := g.connAlign
  omega

theorem Geometry.slot_address (g : Geometry p b) (d : Nat) (bound : d + 8 ≤ 2520) :
    (slotBase b + BitVec.ofNat 64 d).toNat = b.state.toNat + (b.conn + d) := by
  have h := subvalid g.arena g.slot_inside
  rw [offset_nat (d := d) (w := 8) h bound (by decide),g.slot_pos,Nat.add_assoc]

def slotWord (b : Buffers) (m : Bytes) (d : Nat) :=
  readLE (view m b.state) (b.conn + d) 8

theorem View.slot_read (h : View b mem m) (g : Geometry p b) (d : Nat)
    (bound : d + 8 ≤ 2520) :
    wordAt mem (slotBase b + BitVec.ofNat 64 d) = BitVec.ofNat 64 (slotWord b m d) := by
  unfold wordAt slotWord
  rw [g.slot_address d bound]
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  have valid : b.state.toNat + b.extent ≤ 2^64 := g.arena
  have slot := g.slot
  let a := BitVec.ofNat 64 (b.state.toNat + (b.conn+d) + i)
  have ha : a.toNat = b.state.toNat + (b.conn+d) + i := by
    simp only [a,BitVec.toNat_ofNat]; omega
  have hit : b.arena.Contains a := by
    change b.state.toNat ≤ a.toNat ∧ a.toNat < b.state.toNat + b.extent
    omega
  have eq := h a (.inr (.inl hit))
  rw [ha] at eq
  simpa only [view,Nat.add_assoc] using eq

theorem slot_bound (b : Buffers) (m : Bytes) (d : Nat) : slotWord b m d < 2^64 :=
  readLE_bound _ _ 8

theorem lengthWord (b : Buffers) (m : Bytes) :
    slotWord b m 104 = (directory b m).length := by
  simp only [slotWord,directory,controls,current]

theorem queuedWord (b : Buffers) (m : Bytes) :
    slotWord b m 224 = (directory b m).queued := by
  simp only [slotWord,directory,controls,pending]

theorem floorWord (b : Buffers) (m : Bytes) :
    slotWord b m 216 = (directory b m).floor := by
  simp only [slotWord,directory,controls,floorOffset]

theorem liveWord (b : Buffers) (m : Bytes) :
    slotWord b m 136 = (directory b m).inUse := by
  unfold slotWord directory controls current
  simp only [Nat.add_assoc]

theorem spareWord (b : Buffers) (m : Bytes) :
    slotWord b m 192 = (directory b m).extra := by
  unfold slotWord directory controls spare
  simp only [Nat.add_assoc]

theorem nat64 {n : Nat} (small : n < 2^64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem same64 {x y : Nat} (left : x < 2^64) (right : y < 2^64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y := by
  rw [← BitVec.toNat_inj,nat64 left,nat64 right]

end Quic.FrameNewCid.Registered
