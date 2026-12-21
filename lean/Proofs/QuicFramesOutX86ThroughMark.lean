import Expected.QuicFramesOutX86PutCall
import Expected.QuicFramesOutX86RecordCall
import Proofs.QuicFramesOutX86MarkBack

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {m : Bytes} {c : GateUse} {initial : UInt64} {t : Cpu}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}


noncomputable def markPath (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (c : GateUse) :
    List (Observation (Sum MarkLog α)) :=
  [.step (callEvent p b (markCall c))] ++
      [.nested .mark (.inl (markLog p b calls c))]

theorem markCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (c : GateUse) :
    cost (markCharge charge) (markPath α p b calls c) ≤ 7 := by
  cases p <;> cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem throughMark (e : Loaded l a) (z : MarkImage a)
    (rest : Children Cpu) (ready : BeforeMark a m n c s)
    (value : Quic.StreamFree.Registered.wordAt m (a.b.packet+40) = initial.toBitVec) :
    ∃ t m', Route engine os.profile a.b (markChildren a rest)
        (markPath rest.Log os.profile a.b a.calls c) s t ∧
      Active a t (afterMark c) n ∧ Marked a.b initial m m' ∧
      Quic.StreamFree.Registered.wordAt m' (a.b.packet+40) = Elicit.mark initial.toBitVec ∧
      Installed os.profile a.b m' (bytes t.mem) (dataSlots a) := by
  obtain ⟨step,grant⟩ := enterMark e z ready
  obtain ⟨t,run,cert,unique,post⟩ := grant.run e z rest value
  obtain ⟨frame,m',effect,flags,slots⟩ := grant.effect e post
  have present : used os.profile .mark := Call.cryptoMark.present _
  refine ⟨t,m',?_,ready.back e grant frame post,effect,flags,slots⟩
  exact .append (.block step (callScope e (markCall c)))
    (.call .mark present (congrArg some grant.pc) run cert unique)

end Quic.FramesOut.X86_64
