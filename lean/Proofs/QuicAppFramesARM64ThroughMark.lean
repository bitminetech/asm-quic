import Expected.QuicAppFramesARM64PutCall
import Expected.QuicAppFramesARM64RecordCall
import Proofs.QuicAppFramesARM64MarkBack

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {c : Control} {initial : UInt64} {t : Arm64.State}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}


noncomputable def markPath (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (c : Control) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog (Sum RecordLog (Sum MarkLog α))))) :=
  (markSetupLog b c).map Observation.step ++
    ([.step (callEvent b (markCall c))] ++
      [.nested .mark (.inr (.inr (.inr (.inl (markLog p b calls c)))))])

theorem markCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (c : Control) :
    cost (gateCharge (varintCharge (recordCharge (markCharge charge)))) (markPath α p b calls c) ≤ 7 := by
  cases p <;> cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem throughMark (e : Loaded l a) (z : MarkImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) (h : Active a s (beforeMarkPC c) n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    (value : Quic.StreamFree.Registered.wordAt m (a.b.packet+40) = initial.toBitVec) :
    ∃ t m', Route engine os.profile a.b (gateChildren a ring
        (varintChildren a (recordChildren a (markChildren a rest))))
        (markPath rest.Log os.profile a.b a.calls c) s t ∧
      Active a t (afterMark c) n ∧ Marked a.b initial m m' ∧
      Quic.StreamFree.Registered.wordAt m' (a.b.packet+40) = Elicit.mark initial.toBitVec ∧
      Installed os.profile a.b m' (bytes t.mem) (controlSlots a) := by
  obtain ⟨v,setup,ready,scope⟩ := setupMark e c h bank
  obtain ⟨step,grant⟩ := enterMark e ready
  obtain ⟨t,run,cert,unique,post⟩ := grant.run e z rest value
  obtain ⟨frame,m',effect,flags,slots⟩ := grant.effect e post
  have present : used os.profile .mark := Call.doneMark.present _
  refine ⟨t,m',?_,ready.back e grant frame post,effect,flags,slots⟩
  exact .append (.block setup scope) (.append (.block step (callScope e (markCall c)))
    (.call .mark present (congrArg some grant.pc) run cert unique))

end Quic.AppFrames.ARM64
