import Expected.QuicLookupX86_64
import Proofs.QuicLookupBounds
import Proofs.QuicSlotX86Baseline

namespace Quic.Lookup.X86_64
open X86
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {os : OS} {k : TableKind} {s t u : Cpu} {es : List Obs}

abbrev Until (c : Call os k) := Prefix (advance k c.d.b) (fun s => s.rip = c.d.b.ret)

theorem codeWidth (c : Call os k) :
    (c.d.b.code os.profile k).size = 48 := by cases os <;> cases k <;> rfl

theorem childWidth (c : Call os k) :
    (c.d.b.callee os.profile).size = 45 := by cases os <;> rfl

theorem childPath (c : Call os k)
    (run : Slot.X86_64.Fetched c.d.ch.actualEntry s es t)
    (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.1) : Until c s t := by
  induction run with
  | done => exact .done _
  | @next s t i rest live hit tail ih =>
    have inside : (c.d.b.callee os.profile).Contains s.rip :=
      fetches (Slot.X86_64.observe s i) (by simp)
    refine .next (fun eq => c.d.valid.ret.2 (eq ▸ inside)) ?_
      (ih fun o ho => fetches o (List.mem_cons_of_mem _ ho))
    have out : ¬ (c.d.b.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < c.d.b.entry.toNat + 48) := by
      intro bad
      apply c.d.valid.distinct s.rip _ inside
      unfold Quic.Baseline.Region.Contains
      rw [codeWidth]
      exact bad
    unfold Quic.Baseline.Region.Contains at inside
    rw [childWidth] at inside
    change c.d.b.target.toNat ≤ s.rip.toNat ∧ s.rip.toNat < c.d.b.target.toNat + 45 at inside
    rw [c.d.target] at hit
    simp only [advance,live,Option.isSome_none,Bool.false_eq_true,if_false,if_neg out,if_pos inside,
      hit,Option.map_some]

theorem Route.first {c : Call os k} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s i pc live loaded _ _ =>
    refine .next (fun eq => c.d.valid.ret.1 (eq ▸ pc)) ?_ (.done _)
    unfold Quic.Baseline.Region.Contains at pc
    rw [codeWidth] at pc
    change c.d.b.entry.toNat ≤ s.rip.toNat ∧ s.rip.toNat < c.d.b.entry.toNat + 48 at pc
    simp only [advance,live,Option.isSome_none,Bool.false_eq_true,if_false,if_pos pc,loaded,Option.map_some]
  | slot _ _ _ run fetches => exact childPath c run.2 fetches
  | append _ _ left right => exact left.trans right

end Quic.Lookup.X86_64
