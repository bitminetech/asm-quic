import Proofs.QuicStreamAdvanceAccess
import Proofs.QuicStreamAdvanceARM64Unique
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}


open Quic.RangesRemove.ARM64 (data)

theorem fetchAndWidth {base : Address}
    {es : List Quic.RangesRemove.ARM64.Event} {t : State}
    (tr : R.Traced base es s t)
    {event : Quic.RangesRemove.ARM64.Event} (member : event ∈ es) :
    (∃ i, event.pc = base + BitVec.ofNat 64 i ∧
      0 < removeWidth base event.pc ∧ i + removeWidth base event.pc ≤ 84) ∧
    positive (data event) := by
  induction tr with
  | nil => simp at member
  | @next s t u i ev es pc seen step _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    case inr => exact ih h
    rw [← seen]
    constructor
    · have hi : i.val < 21 := i.isLt
      exact ⟨4*i.val,rfl,by change 0 < 4;decide,by change 4*i.val + 4 ≤ 84;omega⟩
    · simp only [data,Quic.RangesRemove.ARM64.observe,Quic.RangesRemove.ARM64.event]
      split <;> simp [positive]

end Quic.StreamAdvance.ARM64
