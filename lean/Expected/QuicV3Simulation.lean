import Expected.QuicV3Baseline
import Requirements.QuicV2

namespace Quic.V3
open Quic.Slot.Registered (Obs)
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

/-- Split on selectors only. Each block lists the addresses and widths
    observed at the actual instructions, including the final return. -/
structure Blocks where
  enter : List Obs
  empty : List Obs
  short : Nat → List Obs
  lead : Nat → List Obs
  more : Nat → List Obs
  store : Nat → List Obs
  finish : List Obs
  setupBound : enter.length ≤ 4
  failBound : empty.length ≤ 6
  shortBound : ∀ i, (short i).length ≤ 20
  leadBound : ∀ i, (lead i).length ≤ 16
  moreBound : ∀ i, (more i).length ≤ 8
  storeBound : ∀ j, (store j).length ≤ 8
  finishBound : finish.length ≤ 4

def copies (b : Blocks) (i : Nat) : Nat → List Obs
  | 0 => []
  | j+1 => copies b i j ++ b.more (i+(j+1))

def plan (b : Blocks) (stop : Nat) : Nat → Nat → List Nat → List Obs
  | 0, _, _ => b.finish
  | _+1, _, [] => b.empty
  | k+1, i, n::ns =>
      if i+n ≤ stop then
        (((b.lead i ++ copies b i (n-1)) ++ b.store (2-k)) ++ plan b stop k (i+n) ns)
      else b.short i

def trace (make : Args → Blocks) (a : Args) (tags : List Nat) :=
  (make a).enter ++ plan (make a) a.stop 3 a.first tags

end Quic.V3
