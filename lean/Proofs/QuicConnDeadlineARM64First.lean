import Expected.QuicConnDeadlineARM64
import Proofs.QuicLookupARM64First
import Proofs.QuicWakeAtARM64
import Proofs.QuicConnDeadlineGeometry
import Proofs.QuicConnDeadlineARM64Decode

namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

abbrev Until (c : Call os) := Prefix advance (fun s => s.pc = c.d.ret)

theorem wakeEqual (os : OS) : Quic.Baseline.Equal (wake os).Requirements := by
  cases os
  · exact WakeAt.ARM64.linux_equal
  · exact WakeAt.ARM64.windows_equal
  · exact WakeAt.ARM64.macos_equal

theorem childPath (c : Call os)
    (run : Rd8.ARM64.Fetched (WakeAt.ARM64.program c.d.target) s es t)
    (fetches : ∀ o ∈ es, c.d.child.Contains o.1) : Until c s t := by
  induction run with
  | done => exact .done _
  | @next s t i rest live hit tail ih =>
    have inside : c.d.child.Contains s.pc :=
      fetches (Rd8.ARM64.observe s i) (by simp)
    refine .next (fun eq => c.loans.ret.2 (eq ▸ inside)) ?_
      (ih fun o ho => fetches o (List.mem_cons_of_mem _ ho))
    exact Lookup.ARM64.atomic (p := WakeAt.ARM64.program c.d.target) rfl rfl live hit

theorem Route.first (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | one pc live loaded _ _ =>
    refine .next (fun eq => c.loans.ret.1 (eq ▸ pc)) ?_ (.done _)
    exact Lookup.ARM64.atomic rfl rfl live loaded
  | @child j time prior s t run =>
    have path : Rd8.ARM64.Fetched (WakeAt.ARM64.program (c.d.ch j).actualEntry) s
        (c.d.events os.profile j time prior) t := run.run.2
    rw [c.d.dest] at path
    exact childPath c path (c.loans.tracePC j time prior)
  | append _ _ left right => exact left.trans right

theorem Route.cons {e : Obs} {xs} (a : Route c s [e] t) (b : Route c t xs u) :
    Route c s (e :: xs) u := .append a b

end Quic.ConnDeadline.ARM64
