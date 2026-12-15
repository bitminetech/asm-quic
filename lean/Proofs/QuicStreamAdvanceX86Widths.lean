import Proofs.QuicStreamAdvanceAccess
import Proofs.QuicStreamAdvanceX86Unique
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


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}


open Quic.RangesRemove.X86_64 (data)

theorem fetchAndWidth {base : Address}
    {es : List Quic.RangesRemove.X86_64.Event} {t : Cpu}
    (tr : R.Traced base es s t)
    {event : Quic.RangesRemove.X86_64.Event} (member : event ∈ es) :
    (∃ i, event.pc = base + BitVec.ofNat 64 i ∧
      0 < removeWidth base event.pc ∧ i + removeWidth base event.pc ≤ 73) ∧
    positive (data event) := by
  induction tr with
  | nil => simp at member
  | @next s t k i ev es site pc seen live step _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    case inr => exact ih h
    rw [← seen]
    constructor
    · refine ⟨i,rfl,?_⟩
      change 0 < removeWidth base (addr base i) ∧ i + removeWidth base (addr base i) ≤ 73
      have small := removeBound site
      have off : (addr base i - base).toNat = i := by
        rw [show addr base i - base = BitVec.ofNat 64 i by unfold addr Quic.HeapFree.X86_64.addr;bv_omega,
          BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      unfold removeWidth
      rw [off]
      exact (show ∀ j ∈ Quic.RangesRemove.X86_64.offsets,
        let w := ((Quic.RangesRemove.X86_64.offsets ++ [73]).find? (j < ·)).getD j - j
        0 < w ∧ j + w ≤ 73 by decide +kernel) i site
    · simp only [data,Quic.RangesRemove.X86_64.observe,Quic.RangesRemove.X86_64.event]
      split <;> simp [positive]

end Quic.StreamAdvance.X86_64
