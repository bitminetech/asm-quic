import Proofs.QuicOnLossTimerLookup
namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000



variable {v : Address} {n : Nat}


theorem Bound.window (h : Bound l d p) (g : Geometry pr p) (k : Lookup) :
    inside (p.code pr) (d k.index).actualCall (k.block pr).2.length := by
  have fit : callOffset pr k.index + (k.block pr).2.length ≤ (p.code pr).size := by
    change _ ≤ (fetchImage pr).length
    cases pr <;> cases k <;> decide +kernel
  have pos : 0 < (k.block pr).2.length := by cases pr <;> cases k <;> decide +kernel
  rw [actual_call h.links h.located h.entry]
  exact inside_offset g.code fit pos

end Quic.OnLossTimer.Registered
