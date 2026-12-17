import Proofs.QuicConnFreeResult
import Proofs.QuicConnFreePlan

namespace Quic.ConnFree.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)

theorem cleared_view {p : Buffers} {prof : Profile} {mem m out : Bytes} {l : Layout}
    (g : Geometry prof p) (view : View p mem m) (fit : l.conn + 4 + 4 ≤ p.extent)
    (store : out = cleared mem (ptr p (l.conn + 4))) :
    Updated p mem out ((Write.mk l.used 4 0).apply m) := by
  rw [store]
  refine ⟨view.write g fit (by decide), ?_⟩
  intro v away
  unfold cleared Write.apply
  dsimp only
  rw [if_neg]
  exact fun hit => away (submem (g.state fit (by decide)) hit)

end Quic.ConnFree.Registered
