import Proofs.QuicFramesOutExtend

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address} {flags : UInt64}

theorem Installed.writeState (bank : Installed p b m t slots) (g : Geometry p b)
    (hit : inside b.state v 8) (store : u = Quic.StreamFree.Registered.written t v w) :
    Installed p b (Quic.StreamFree.Registered.written m v w) u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x away
    simp only [Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,bank.outside x away]
  · intro d value live
    refine (sameWord g.scratch (bank.aligned d _ live).1 ?_).trans (bank.value d _ live)
    intro x here
    have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat + 8) :=
      fun h => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) x
        (submem hit h) (submem (Geometry.scratchStack p b) here)
    simp only [Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,miss,if_false]

open Quic.StreamFree.Registered (written)

inductive Field where
  | keys | count | deadline | crypto | flags | retire | charged
  deriving DecidableEq

def Field.loc (b : Buffers) : Field → Address
  | .keys => b.sprec
  | .count => b.sprec+40
  | .deadline => b.sprec+48
  | .crypto => b.sprec+384
  | .flags => b.connection+72
  | .retire => b.connection+224
  | .charged => b.connection+2120

def Field.index (b : Buffers) : Field → Nat
  | .keys => 344 + 496*b.space
  | .count => 344 + 496*b.space + 40
  | .deadline => 344 + 496*b.space + 48
  | .crypto => 344 + 496*b.space + 384
  | .flags => 72
  | .retire => 224
  | .charged => 2120

variable {x y : Field}

theorem Field.changed (b : Buffers) (x : Field) : Region.mk (x.loc b) 8 ∈ b.changed := by
  cases x <;> simp [Field.loc,Buffers.changed]

theorem Field.write (b : Buffers) (p : Profile) (x : Field) : writes p b (x.loc b) 8 :=
  .inl ⟨_,x.changed b,includes (Nat.le_refl 8)⟩

theorem Field.valid (g : Geometry p b) (x : Field) : inside b.state (x.loc b) 8 :=
  g.changedInside (x.changed b)

theorem Field.bounds (g : Geometry p b) (x : Field) : x.index b + 8 ≤ 2520 := by
  have := g.space
  cases x <;> simp only [index] <;> omega

theorem Field.location (b : Buffers) (x : Field) :
    x.loc b = b.connection + BitVec.ofNat 64 (x.index b) := by
  cases x <;> simp only [loc,index,Buffers.sprec,BitVec.ofNat_add,BitVec.add_assoc] <;> rfl

theorem Field.nat (g : Geometry p b) (x : Field) :
    (x.loc b).toNat = b.connection.toNat + x.index b := by
  rw [x.location]
  exact offset_nat (subvalid g.state g.connRange) (x.bounds g) (by decide)

theorem Field.aligned (g : Geometry p b) (x : Field) :
    (x.loc b).toNat % 8 = 0 := by
  rw [x.location]
  apply g.connAligned (x.bounds g)
  cases x <;> simp only [index] <;> omega

theorem Field.distinct (g : Geometry p b) (ne : x ≠ y) :
    (x.loc b).toNat + 8 ≤ (y.loc b).toNat ∨ (y.loc b).toNat + 8 ≤ (x.loc b).toNat := by
  rw [x.nat g,y.nat g]
  have := g.space
  cases x <;> cases y <;> first | contradiction | simp only [index];omega

theorem Field.preserved (g : Geometry p b) (m : Bytes) (x : Field) (w : Address)
    (y : Field) (ne : x ≠ y) :
    wordAt (written m (x.loc b) w) (y.loc b) = wordAt m (y.loc b) :=
  wordPreserved _ _ _ _ (Field.distinct g ne)

theorem Field.stream (g : Geometry p b) (m : Bytes) (x : Field) (w : Address)
    {s : AppFrames.Registered.Slot} (hs : s ∈ b.slots) :
    AppFrames.Registered.SlotWords (b.stream s.index) (wordAt m) (wordAt (written m (x.loc b) w)) := by
  intro d fit
  apply wordPreserved
  left
  have addr : (b.stream s.index + BitVec.ofNat 64 d).toNat = (b.stream s.index).toNat + d :=
    offset_nat (g.slot hs) fit (by decide)
  rw [x.nat g,addr,g.streamNat hs,g.connection_nat]
  have := x.bounds g
  have := g.conn
  unfold Buffers.streamOffset
  omega

theorem Field.outside (m : Bytes) (x : Field) (w : Address) (v : Address)
    (miss : ¬ (Region.mk (x.loc b) 8).Contains v) :
    written m (x.loc b) w v.toNat = m v.toNat :=
  if_neg miss

end Quic.FramesOut.Registered
