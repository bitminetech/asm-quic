import Expected.QuicStreamAdvanceRISCV64Full
import Proofs.QuicStreamAdvanceRISCV64Resume
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {b c h : Address} {s t u : RAMMachine} {xs ys : List Event}

theorem FullSteps.append (x : FullSteps b c h xs s t) (y : FullSteps b c h ys t u) :
    FullSteps b c h (xs ++ ys) s u := by
  induction x with
  | stop => exact y
  | wrapper site pc step _ ih => exact .wrapper site pc step (ih y)
  | callee site pc step _ ih => exact .callee site pc step (ih y)
  | removal site pc step _ ih => exact .removal site pc step (ih y)

theorem Steps.full (x : Steps b h xs s t) : FullSteps b c h xs s t := by
  induction x with
  | stop => exact .stop _
  | wrapper site pc step _ ih => exact .wrapper site pc step ih
  | callee site pc step _ ih => exact .callee site pc step ih

theorem removeFull {ctx : R.RunContext} {es : List Quic.RangesRemove.RISCV64.Event}
    (x : R.Traced ctx es s t) :
    FullSteps b ctx.base h (es.map (removeEvent ctx.base)) s t := by
  induction x with
  | nil => exact .stop _
  | next site pc seen step _ ih =>
    subst_vars
    exact .removal site pc step ih

end Quic.StreamAdvance.RISCV64
