import Expected.QuicStreamAdvanceARM64Full
import Proofs.QuicStreamAdvanceARM64Resume
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {b c h : Address} {s t u : State} {xs ys : List Event}

theorem FullSteps.append (x : FullSteps b c h xs s t) (y : FullSteps b c h ys t u) :
    FullSteps b c h (xs ++ ys) s u := by
  induction x with
  | stop => exact y
  | wrapper pc step _ ih => exact .wrapper pc step (ih y)
  | callee pc step _ ih => exact .callee pc step (ih y)
  | removal pc step _ ih => exact .removal pc step (ih y)

theorem Steps.full (x : Steps b h xs s t) : FullSteps b c h xs s t := by
  induction x with
  | stop => exact .stop _
  | wrapper pc step _ ih => exact .wrapper pc step ih
  | callee pc step _ ih => exact .callee pc step ih

theorem removeFull {es : List Quic.RangesRemove.ARM64.Event}
    (x : R.Traced c es s t) :
    FullSteps b c h (es.map (removeEvent c)) s t := by
  induction x with
  | nil => exact .stop _
  | next pc seen step _ ih =>
    subst_vars
    exact .removal pc step ih

end Quic.StreamAdvance.ARM64
