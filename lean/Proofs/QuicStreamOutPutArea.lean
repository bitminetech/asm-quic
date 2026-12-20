import Proofs.QuicStreamOutBinding

namespace Quic.StreamOut.Registered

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

theorem Field.outCode (g : Geometry p b) {v : Address} {n : Nat}
    (span : inside (b.code p) v n) :
    (Region.mk (Field.out p b) 16).Disjoint ⟨v,n⟩ :=
  fun _ out code => (g.codeProtected (submem span code)).2.2.2.2 (submem (Field.outArea g) out)

theorem Field.inputRead (g : Geometry p b) : reads p b (Field.input p b) 8 :=
  .inr (.inr (.inr (Field.inputHit g)))

theorem Field.capacityRead (g : Geometry p b) : reads p b (Field.cap p b) 8 :=
  .inr (.inr (.inr (Field.capInside g)))

theorem Field.firstWrite (g : Geometry p b) : writes p b (Field.out p b) 8 :=
  .inr (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Field.outArea g)
    (includes (by decide))))))

end Quic.StreamOut.Registered
