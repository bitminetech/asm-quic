import Proofs.QuicFramesOutBinding

namespace Quic.FramesOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (submem)

variable {p : Profile} {b : Buffers}

theorem VarField.outCode (g : Geometry p b) {v : Address} {n : Nat}
    (span : inside (b.code p) v n) :
    (Region.mk (VarField.out p b) 16).Disjoint ⟨v,n⟩ :=
  fun _ out code => (g.codeProtected (submem span code)).2.2.2.2 (submem (VarField.outArea g) out)

theorem VarField.inputRead (g : Geometry p b) : reads p b (VarField.input p b) 8 :=
  .inr (.inr (.inr (VarField.inputHit g)))

theorem VarField.capacityRead (g : Geometry p b) : reads p b (VarField.cap p b) 8 :=
  .inr (.inr (.inr (VarField.capInside g)))

theorem VarField.firstWrite (g : Geometry p b) : writes p b (VarField.out p b) 8 :=
  .inr (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (VarField.outArea g)
    (includes (by decide))))))

end Quic.FramesOut.Registered
