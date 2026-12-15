import Expected.QuicOnStreamResetX86_64
import Proofs.QuicLookupX86_64Finish
import Proofs.QuicOnStreamResetBaseline
import Proofs.QuicOnStreamResetX86_64Decode

namespace Quic.OnStreamReset.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

abbrev Until (c : Call os) := Prefix (advance c.d) (fun s => s.rip = c.d.ret ∨ s.rip = c.d.reset.actualEntry)

theorem width (c : Call os) : c.d.code.size = 63 := by cases os <;> rfl

theorem childStep (h : Lookup.X86_64.advance .stream c.d.d.b s = some t) :
    ¬ (s.rip = c.d.ret ∨ s.rip = c.d.reset.actualEntry) ∧ advance c.d s = some t := by
  have location : (c.d.d.b.code os.profile .stream).Contains s.rip ∨
      (c.d.d.b.callee os.profile).Contains s.rip := by
    unfold Lookup.X86_64.advance at h
    split at h
    · cases h
    split at h
    · next hit =>
      left
      have n : (c.d.d.b.code os.profile .stream).size = 48 := by cases os <;> rfl
      unfold Region.Contains;rw [n];exact hit
    split at h
    · next hit =>
      right
      have n : (c.d.d.b.callee os.profile).size = 45 := by cases os <;> rfl
      unfold Region.Contains;rw [n];exact hit
    · cases h
  have no : ¬ c.d.code.Contains s.rip := fun hit =>
    location.elim (c.loans.separate.1 _ hit) (c.loans.separate.2 _ hit)
  refine ⟨fun h => h.elim
    (fun eq => location.elim (fun bad => c.loans.ret.2.1 (eq ▸ bad)) (fun bad => c.loans.ret.2.2 (eq ▸ bad)))
    (fun eq => location.elim (fun bad => c.loans.destination.2.1 (eq ▸ bad))
      (fun bad => c.loans.destination.2.2 (eq ▸ bad))),?_⟩
  unfold Region.Contains at no
  rw [width] at no
  change ¬ (c.d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < c.d.entry.toNat+63) at no
  unfold advance
  rw [if_neg no];exact h

theorem childPath (c : Call os) (a : Child os) (same : c.d.d.b = a.d.b)
    (run : Lookup.X86_64.Until a s t) : Until c s t := by
  induction run with
  | done => exact .done _
  | next _ h _ ih =>
    rw [← same] at h
    exact .next (childStep (c := c) h).1 (childStep (c := c) h).2 ih

theorem Route.first (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s i pc live loaded _ _ =>
    refine .next (fun h => h.elim (fun eq => c.loans.ret.1 (eq ▸ pc))
      (fun eq => c.loans.destination.1 (eq ▸ pc))) ?_ (.done _)
    unfold Region.Contains at pc
    rw [width] at pc
    change c.d.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < c.d.entry.toNat+63 at pc
    unfold advance
    rw [if_pos pc,live]
    simp [loaded]
  | stream same _ run => exact childPath c _ same.1 run.first.1
  | append _ _ left right => exact left.trans right

theorem Route.cons {e : Obs} {xs} (a : Route c s [e] t) (b : Route c t xs u) :
    Route c s (e :: xs) u := .append a b

structure Ran (c : Call os) (a : Child os) (t : Cpu) (es : List Obs) : Prop where
  run : Lookup.Witness (lookup os) a t es
  path : Route c a.s es t
  nested : Nested (lookup os) c.d es
  same : Lookup.Public c.d.d a.d

theorem invoke (a : Child os) (same : Lookup.Public c.d.d a.d) (edge : c.d.d.l = a.d.l) :
    ∃ t es, Ran c a t es := by
  obtain ⟨t,es,w⟩ := Lookup.X86_64.total os .stream a
  exact ⟨t,es,w,.stream same edge w,⟨a,t,same,edge,w⟩,same⟩

end Quic.OnStreamReset.X86_64
