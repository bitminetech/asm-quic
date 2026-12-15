import Expected.QuicStreamAdvanceX86Full
import Proofs.QuicStreamAdvanceX86Resume
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {b c h : Address} {s t u : Cpu} {xs ys : List Event}

theorem FullSteps.append (x : FullSteps b c h xs s t) (y : FullSteps b c h ys t u) :
    FullSteps b c h (xs ++ ys) s u := by
  induction x with
  | stop => exact y
  | wrapper site pc live step _ ih => exact .wrapper site pc live step (ih y)
  | callee site pc live step _ ih => exact .callee site pc live step (ih y)
  | removal site pc live step _ ih => exact .removal site pc live step (ih y)

theorem Steps.full (x : Steps b h xs s t) : FullSteps b c h xs s t := by
  induction x with
  | stop => exact .stop _
  | wrapper site pc live step _ ih => exact .wrapper site pc live step ih
  | callee site pc live step _ ih => exact .callee site pc live step ih

theorem removeFull {es : List Quic.RangesRemove.X86_64.Event}
    (x : R.Traced c es s t) :
    FullSteps b c h (es.map (removeEvent c)) s t := by
  induction x with
  | nil => exact .stop _
  | next site pc seen live step _ ih =>
    subst_vars
    exact .removal site pc live step ih

end Quic.StreamAdvance.X86_64
