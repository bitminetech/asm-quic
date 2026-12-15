import Expected.QuicConnDeadlineX86_64
import Proofs.QuicLookupX86_64First
import Proofs.QuicWakeAtX86
import Proofs.QuicConnDeadlineGeometry
import Proofs.QuicConnDeadlineX86_64Decode

namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

abbrev Until (c : Call os) := Prefix (advance c.d) (fun s => s.rip = c.d.ret)

theorem width (c : Call os) : c.d.code.size = 187 := by cases os <;> rfl

theorem wakeEqual (os : OS) : Quic.Baseline.Equal (wake os).Requirements := by
  cases os
  · exact WakeAt.X86_64.linux_equal
  · exact WakeAt.X86_64.windows_equal
  · exact WakeAt.X86_64.macos_equal

theorem childPath (c : Call os)
    (run : WakeAt.X86_64.Fetched c.d.target s es t)
    (fetches : ∀ o ∈ es, c.d.child.Contains o.1) : Until c s t := by
  induction run with
  | done => exact .done _
  | @next s t i rest live hit tail ih =>
    have inside : c.d.child.Contains s.rip :=
      fetches (WakeAt.X86_64.observe s i) (by simp)
    refine .next (fun eq => c.loans.ret.2 (eq ▸ inside)) ?_
      (ih fun o ho => fetches o (List.mem_cons_of_mem _ ho))
    have outside : ¬ (c.d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < c.d.entry.toNat+187) := by
      intro yes
      apply c.loans.distinct _ _ inside
      unfold Region.Contains
      rw [width]
      exact yes
    unfold advance
    rw [if_neg outside,live]
    simp [hit]

theorem Route.first (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s i pc live loaded _ _ =>
    refine .next (fun eq => c.loans.ret.1 (eq ▸ pc)) ?_ (.done _)
    unfold Region.Contains at pc
    rw [width] at pc
    change c.d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < c.d.entry.toNat+187 at pc
    unfold advance
    rw [if_pos pc,live]
    simp [loaded]
  | @child j time prior s t run =>
    have path : WakeAt.X86_64.Fetched (c.d.ch j).actualEntry s
        (c.d.events os.profile j time prior) t := run.run.2
    rw [c.d.dest] at path
    exact childPath c path (c.loans.tracePC j time prior)
  | append _ _ left right => exact left.trans right

theorem Route.cons {e : Obs} {xs} (a : Route c s [e] t) (b : Route c t xs u) :
    Route c s (e :: xs) u := .append a b

end Quic.ConnDeadline.X86_64
