import Proofs.QuicStreamFrameBinding

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (submem)

theorem addrDistinct {v u : Address} {n m : Nat} (a : (Region.mk v n).Valid)
    (b : (Region.mk u m).Valid) (dis : (Region.mk v n).Disjoint ⟨u,m⟩)
    (i j : Nat) (hi : i < n) (hj : j < m) :
    v + BitVec.ofNat 64 i ≠ u + BitVec.ofNat 64 j := by
  intro eq
  have h := inside_offset a (d := i) (w := 1) hi (by decide)
  have f := inside_offset b (d := j) (w := 1) hj (by decide)
  rw [eq] at h
  exact dis (u + BitVec.ofNat 64 j) (submem h (by simp [Region.Contains])) (submem f (by simp [Region.Contains]))

variable {p : Profile} {b : Buffers}

theorem Field.outCode (j : Field) (g : Geometry p b) {v : Address} {n : Nat}
    (span : inside (b.code p) v n) :
    (Region.mk (j.out p b) 16).Disjoint ⟨v,n⟩ :=
  fun _ out code => (g.codeProtected (submem span code)).2.2.2 (submem (j.outArea g) out)

theorem Field.inputRead (j : Field) (g : Geometry p b) : reads p b (j.input b) 8 := by
  rcases j.inputHit g with slot|args
  · exact .inr (.inl slot)
  · exact .inr (.inr (.inl args))

theorem Field.capacityRead (g : Geometry p b) : reads p b (Field.cap p b) 8 :=
  .inr (.inr (.inr (.inr (Field.capInside g))))

theorem Field.firstWrite (j : Field) (g : Geometry p b) : writes p b (j.out p b) 8 :=
  .inr (.inr (.inr (Quic.StreamFree.Registered.subinside (j.outArea g)
    (includes (by decide)))))

end Quic.StreamFrame.Registered
