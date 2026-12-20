import Proofs.QuicAppFramesARM64RecordSetup
import Proofs.QuicAppFramesARM64RecordBack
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

variable {m : Bytes} {c : Recorded} {count : UInt64} {t : Arm64.State}

variable {n : Nat}

noncomputable def recordPath (α : Type) (p : Profile) (b : Buffers) (c : Recorded) (count : UInt64) :
    List (Observation (Sum MayElicit.Contract.Observations (Sum PutLog (Sum RecordLog α)))) :=
  (refSetupLog p b c).map Observation.step ++
    ([.step (callEvent b (recordCall c))] ++
      [.nested .record (.inr (.inr (.inl (recordLog p b count))))])

theorem recordCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (c : Recorded) (count : UInt64) :
    cost (gateCharge (varintCharge (recordCharge charge))) (recordPath α p b c count) ≤ 26 := by
  cases c <;> exact Nat.le_of_ble_eq_true rfl

theorem throughRecord (e : Loaded l a) (z : RecordImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) (h : Active a s (refStart c) n)
    (bank : Prepared a m s c.control)
    (data : RecordData a.b m count) :
    ∃ t m', Route engine os.profile a.b (gateChildren a ring (varintChildren a (recordChildren a rest)))
        (recordPath rest.Log os.profile a.b c count) s t ∧
      Active a t (afterRecord c) n ∧ Appended a.b c.control count m m' ∧ RecordOnly a.b m m' ∧
      Installed os.profile a.b m' (bytes t.mem) (controlSlots a) := by
  obtain ⟨v,setup,ready,scope⟩ := setupRecord e c h bank
  obtain ⟨step,grant⟩ := enterRecord e ready
  obtain ⟨t,run,cert,unique⟩ := grant.run e z data rest
  obtain ⟨write,frame⟩ := grant.effect e z data run
  obtain ⟨m',effect,keep,slots⟩ := grant.controls.appendRecord e.geometry write frame
  have present : used os.profile .record := by unfold used;cases os <;> decide +kernel
  refine ⟨t,m',?_,ready.back e z data t run grant,effect,keep,slots⟩
  exact .append (.block setup scope) (.append (.block step (callScope e (recordCall c)))
    (.call .record present (congrArg some grant.pc) run cert unique))

end Quic.AppFrames.ARM64
