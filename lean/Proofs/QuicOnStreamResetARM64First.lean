import Expected.QuicOnStreamResetARM64
import Proofs.QuicLookupARM64Finish
import Proofs.QuicOnStreamResetBaseline
import Proofs.QuicOnStreamResetARM64Decode

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

abbrev Until (c : Call os) := Prefix advance (fun s => s.pc = c.d.ret ∨ s.pc = c.d.reset.actualEntry)

theorem leafPath {k} (c : Call os) (a : Lookup.ARM64.Call os k) (same : c.d.d.b = a.d.b)
    (run : Slot.ARM64.Fetched (Slot.ARM64.program a.d.ch.actualEntry) s es t)
    (fetches : ∀ o ∈ es, (a.d.b.callee os.profile).Contains o.1) : Until c s t := by
  induction run with
  | done => exact .done _
  | @next s t rest i live hit tail ih =>
    have inside : (a.d.b.callee os.profile).Contains s.pc :=
      fetches (Slot.ARM64.observe s i) (by simp)
    rw [← same] at inside
    exact .next (fun h => h.elim (fun eq => c.loans.ret.2.2 (eq ▸ inside))
      (fun eq => c.loans.destination.2.2 (eq ▸ inside)))
      (Lookup.ARM64.atomic (p := Slot.ARM64.program a.d.ch.actualEntry) rfl rfl live hit) (ih fun o ho => fetches o (List.mem_cons_of_mem _ ho))

theorem childPath {k} (c : Call os) (a : Lookup.ARM64.Call os k) (same : c.d.d.b = a.d.b)
    (clear : ¬ (a.d.b.code os.profile k).Contains c.d.ret)
    (dest : ¬ (a.d.b.code os.profile k).Contains c.d.reset.actualEntry)
    (run : Lookup.ARM64.Route a s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | one pc live loaded _ _ =>
    refine .next (fun h => h.elim (fun eq => clear (eq ▸ pc)) (fun eq => dest (eq ▸ pc))) ?_ (.done _)
    exact Lookup.ARM64.atomic rfl rfl live loaded
  | slot _ _ _ run fetches => exact leafPath c a same run.2 fetches
  | append _ _ left right => exact left.trans right

theorem Route.first (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | one pc live loaded _ _ =>
    refine .next (fun h => h.elim (fun eq => c.loans.ret.1 (eq ▸ pc))
      (fun eq => c.loans.destination.1 (eq ▸ pc))) ?_ (.done _)
    exact Lookup.ARM64.atomic rfl rfl live loaded
  | @stream child es t same _ run =>
    exact childPath c child same.1 (by rw [← same.1];exact c.loans.ret.2.1)
      (by rw [← same.1];exact c.loans.destination.2.1) run.checked
  | append _ _ left right => exact left.trans right

theorem Route.cons {e : Obs} {xs} (a : Route c s [e] t) (b : Route c t xs u) :
    Route c s (e :: xs) u := .append a b

structure Ran (c : Call os) (a : Child os) (t : State) (es : List Obs) : Prop where
  run : Lookup.Witness (lookup os) a t es
  path : Route c a.s es t
  nested : Nested (lookup os) c.d es
  same : Lookup.Public c.d.d a.d

theorem invoke (a : Child os) (same : Lookup.Public c.d.d a.d) (edge : c.d.d.l = a.d.l) :
    ∃ t es, Ran c a t es := by
  obtain ⟨t,es,w⟩ := Lookup.ARM64.total os .stream a
  exact ⟨t,es,w,.stream same edge w,⟨a,t,same,edge,w⟩,same⟩

end Quic.OnStreamReset.ARM64
