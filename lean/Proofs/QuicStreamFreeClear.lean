import Proofs.QuicStreamFreeResult
import Proofs.QuicStreamFreePlan

namespace Quic.StreamFree.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)

theorem cleared_view {p : Buffers} {prof : Profile} {mem m out : Bytes} {l : Layout}
    (g : Geometry prof p) (view : View p mem m) (fit : l.stream + 4 + 4 ≤ p.extent)
    (store : out = cleared mem (ptr p (l.stream + 4))) :
    Updated p mem out ((clear l).apply m) := by
  rw [store]
  refine ⟨view.write g fit (by decide), ?_⟩
  intro v away
  unfold cleared Write.apply
  dsimp only
  rw [if_neg]
  exact fun hit => away (submem (g.state fit (by decide)) hit)

end Quic.StreamFree.Registered
