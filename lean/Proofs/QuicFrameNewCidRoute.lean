import Proofs.QuicFrameNewCidSite

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

variable {S : Type} {cpu : Engine S} {p : Profile} {b : Buffers}
variable {s u t : S}

theorem Path.append {xs ys : List Event} (a : Path cpu p b xs s u)
    (d : Path cpu p b ys u t) : Path cpu p b (xs ++ ys) s t := by
  induction a with
  | nil => exact d
  | cons pc sel one _ ih => exact .cons pc sel one (ih d)

end Quic.FrameNewCid.Registered
