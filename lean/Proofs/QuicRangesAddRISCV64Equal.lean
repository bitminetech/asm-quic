import Proofs.QuicRangesAddRISCV64TraceSafety
import Proofs.QuicRangesAddRISCV64Public
import Proofs.QuicRangesAddBaseline

noncomputable section

namespace Quic.RangesAdd.RISCV64

open Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load Event)
open Quic.CrxTouches.Registered (Obs Fits)

attribute [local irreducible] bytes listBytes reference
set_option maxHeartbeats 2000000

private theorem unique_trace {l : Load .linuxRV} {c : Invocation} {a : List Obs} {t : registered.State}
    (input : Entered registered l c) (run : Runs registered l c a t) (done : registered.complete l c t) :
    a = canonicalTrace l c := by
  obtain ⟨u, canonical, finished, _⟩ := registered_functional l c input
  exact (complete_unique (step := registered.step l c) (done := registered.complete l c)
    transition_deterministic (fun _ h _ _ => transition_terminal h) run done canonical finished).1

private theorem registered_paired : Paired registered fun _ _ a _ _ b _ => a = b := by
  intro l k c d a b t u input other layouts key run first done last
  rw [unique_trace input run done, unique_trace other first last]
  exact canonical_public input layouts key

theorem linux_equal : LinuxExpected := by
  refine baseline_of_canonical registered (fun _ _ => transition_deterministic)
    (fun _ _ _ h _ _ => transition_terminal h) ?_ registered_paired
  intro l c input
  obtain ⟨t, run, done, abi, output⟩ := registered_functional l c input
  obtain ⟨bound, access⟩ := canonical_bounds l c input
  refine ⟨canonicalTrace l c, t, run, done, bound, ?_, ?_, abi, access, fetched_effects_empty run⟩
  all_goals
    change (UInt64.ofBitVec (registered.status t), bytes c t) = result registered l c at output
    rw [← output] <;> rfl

end Quic.RangesAdd.RISCV64
