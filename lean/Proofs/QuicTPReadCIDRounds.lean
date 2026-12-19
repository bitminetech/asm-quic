import Proofs.QuicTPReadStagedID
import Proofs.QuicTPReadRounds
import Proofs.QuicTPReadRoute

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Profile)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem Geometry.cidSlotByte (g : Geometry p b) (small : wire.length ≤ 20) (hi : i < wire.length) :
    (b.scratch p).Contains (relativeAddress (b.slot p) i) := by
  have ok := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).1
  unfold inside at ok
  unfold Region.Contains
  omega

theorem StagedID.step (h : StagedID p b m t wire i) (g : Geometry p b)
    (hi : i < wire.length)
    (store : ∀ v : Address, u v.toNat =
      if v = relativeAddress (b.slot p) i then wire[i] else t v.toNat) :
    StagedID p b m u wire (i+1) :=
  h.next g hi (by rw [store,if_pos rfl]) (fun v diff => by rw [store,if_neg diff])

theorem Geometry.cidAccess (g : Geometry p b) (small : wire.length ≤ 20) (hi : i < wire.length) :
    writes p b (relativeAddress (b.slot p) i) 1 := by
  exact .inr (g.slot_part (by omega) (by omega)).1

theorem Segment.cidAccess (h : Segment b m cur last wire) (hi : i < wire.length) :
    reads p b (relativeAddress cur i) 1 :=
  .inr (.inl (h.atIndex hi).1)

theorem nextCIDIndex (small : wire.length ≤ 20) (hi : i < wire.length) :
    let n := wire.length
    BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) ∧
    ((BitVec.ofNat 64 i + 1).toNat < (BitVec.ofNat 64 n).toNat ↔ i+1 < n) := by
  have step : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl
  dsimp only
  rw [step,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i+1 < 2^64 by omega),
    Nat.mod_eq_of_lt (show wire.length < 2^64 by omega)]
  exact ⟨rfl,Iff.rfl⟩

end Quic.TPRead.Registered
