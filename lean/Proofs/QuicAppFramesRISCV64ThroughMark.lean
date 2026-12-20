import Expected.QuicAppFramesRISCV64PutCall
import Expected.QuicAppFramesRISCV64RecordCall
import Proofs.QuicAppFramesRISCV64MarkBack

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {c : Control} {initial : UInt64} {t : RAMMachine}

variable {n : Nat}


noncomputable def markPath (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (c : Control) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog (Sum RecordLog (Sum MarkLog α))))) :=
  (markSetupLog b c).map Observation.step ++
    ([.step (callEvent b (markCall c))] ++
      [.nested .mark (.inr (.inr (.inr (.inl (markLog p b calls c)))))])

theorem markCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (c : Control) :
    cost (gateCharge (varintCharge (recordCharge (markCharge charge)))) (markPath α p b calls c) ≤ 7 := by
  cases p <;> cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem throughMark (e : Loaded l a) (z : MarkImage a) (put : PutImage a) (ring : Load .linuxRV)
    (rest : Children RAMMachine) (h : Active l a s (beforeMarkPC c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a))
    (value : Quic.StreamFree.Registered.wordAt m (a.b.packet+40) = initial.toBitVec) :
    ∃ t m', Route engine .linuxRV a.b (gateChildren a ring
        (varintChildren a put (recordChildren a (markChildren a rest))))
        (markPath rest.Log .linuxRV a.b a.calls c) s t ∧
      Active l a t (afterMark c) n ∧ Marked a.b initial m m' ∧
      Quic.StreamFree.Registered.wordAt m' (a.b.packet+40) = Elicit.mark initial.toBitVec ∧
      Installed .linuxRV a.b m' (bytes a t) (controlSlots a) := by
  obtain ⟨v,setup,ready,scope⟩ := setupMark e c h bank
  obtain ⟨step,grant⟩ := enterMark e z ready
  obtain ⟨t,run,cert,unique,post⟩ := grant.run e z rest value
  obtain ⟨frame,m',effect,flags,slots⟩ := grant.effect e post
  have present : used .linuxRV .mark := Call.doneMark.present _
  refine ⟨t,m',?_,ready.back e grant frame post,effect,flags,slots⟩
  exact .append (.block setup scope) (.append (.block step (callScope e (markCall c)))
    (.call .mark present grant.pc run cert unique))

end Quic.AppFrames.RISCV64
