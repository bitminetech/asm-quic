import Proofs.QuicHeapAllocRegion
import Expected.QuicStreamLostX86_64
import Proofs.QuicStreamLostMemory
import Proofs.QuicStreamLostX86_64Decode

namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}


theorem codeSize (c : Call os) : c.d.b.code os.profile = ⟨c.d.b.entry,127⟩ := by cases os <;> rfl

abbrev Until (c : Call os) := Prefix (advance c.d.b) (fun s => s.rip = c.d.b.ret)

theorem contains {r : Region} {i : Nat} (valid : r.Valid) (fit : i < r.size) :
    r.Contains (addr r.base i) :=
  HeapAlloc.Registered.offset_in valid (a := r.base) (w := r.size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ fit

theorem inCode {r : Region} {a : Val} :
    member r.base r.size a = true ↔ r.Contains a := decide_eq_true_iff

open Quic.CrxTouches.Registered (Obs Chain)

theorem childPath (c : Call os) {base continuation : Address} {es : List Obs}
    (target : base = c.d.b.target)
    (run : Chain (RangesAdd.X86_64.transition base continuation) s es t)
    (fetches : ∀ o ∈ es, (c.d.b.callee os.profile).Contains o.fetch.address) :
    Until c s t := by
  induction run with
  | nil => exact .done _
  | @next s u t o es step _ ih =>
    have hit := fetches o (by simp)
    have rest := ih (fun e he => fetches e (List.mem_cons_of_mem _ he))
    obtain ⟨_,live,_,ins,loaded,rfl,rfl⟩ := step
    change (c.d.b.callee os.profile).Contains s.rip at hit
    have no : member c.d.b.entry 127 s.rip ≠ true := by
      intro yes
      apply c.d.valid.distinct s.rip _ hit
      rw [codeSize]
      exact inCode.mp yes
    have yes : member c.d.b.target 298 s.rip = true := by
      have size : c.d.b.callee os.profile = ⟨c.d.b.target,298⟩ := by cases os <;> rfl
      rw [size] at hit
      exact (inCode (r := ⟨c.d.b.target,298⟩)).mpr hit
    rw [target] at loaded
    refine .next (fun eq => c.d.valid.returnPC.2 (eq ▸ hit)) ?_ rest
    simp only [advance,live,Option.isSome_none,Bool.false_eq_true,if_false,if_neg no,yes,if_true,
      loaded,Option.map_some]

theorem Route.first {es} (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s i pc live load _ =>
    have hit : (c.d.b.code os.profile).Contains s.rip := by
      rw [codeSize]
      exact inCode.mp pc
    refine .next (fun eq => c.d.valid.returnPC.1 (eq ▸ hit)) ?_ (.done _)
    simp only [advance,live,Option.isSome_none,Bool.false_eq_true,if_false,pc,if_true,load,Option.map_some]
  | add _ _ steps fetches _ => exact childPath c c.d.loaded.target steps fetches
  | append _ _ ih jh => exact ih.trans jh

end Quic.StreamLoss.X86_64
