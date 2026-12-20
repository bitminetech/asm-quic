import Proofs.QuicStreamOutRemoveArea

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {b : Buffers} {m s t : Bytes} {q : State}
    {slots : List (Nat × Address)}

theorem Removed.outside (effect : Removed b s t) (g : Geometry p b)
    (bank : Installed p b m s slots) (data : LossImage b (wordAt m) q.losses)
    (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4)
    (v : Address) (away : ¬ Writable p b v) : t v.toNat = s v.toNat := by
  rw [effect,removeAt (bank.lossCount (q := q) g data) pos fit]
  split
  · next eq =>
      have same := BitVec.eq_of_toNat_eq eq
      apply False.elim
      apply away
      rw [same]
      exact .inl ⟨⟨b.stream+128,1⟩,by simp [Buffers.changed],by simp [Region.Contains,listBase]⟩
  split
  · next hit =>
      apply False.elim
      apply away
      refine .inl ⟨lossSlots b,by simp [Buffers.changed,lossSlots],?_⟩
      have start : (b.stream+136).toNat = b.stream.toNat+136 :=
        g.streamWordNat (i := 136) (by decide)
      have base : (listBase b).toNat = b.stream.toNat+128 :=
        g.streamWordNat (i := 128) (by decide)
      change (b.stream+136).toNat ≤ v.toNat ∧ v.toNat < (b.stream+136).toNat+64
      omega
  · rfl

end Quic.StreamOut.Registered
