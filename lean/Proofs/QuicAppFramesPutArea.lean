import Proofs.QuicAppFramesBinding
import Proofs.QuicAppFramesRecordArea

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (submem)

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

end Quic.AppFrames.Registered
