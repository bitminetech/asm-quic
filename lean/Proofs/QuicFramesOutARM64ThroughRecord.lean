import Proofs.QuicFramesOutARM64RecordBack
namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

variable {m : Bytes} {c : Address} {count : UInt64} {t : Arm64.State}

variable {n : Nat}

noncomputable def recordPath (α : Type) (p : Profile) (b : Buffers) (count : UInt64) :
    List (Observation (Sum RecordLog α)) :=
  [.step (callEvent b Call.cryptoRecord)] ++
      [.nested .record (.inl (recordLog p b count))]

theorem recordCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (count : UInt64) :
    cost (recordCharge charge) (recordPath α p b count) ≤ 20 := by
  exact Nat.le_of_ble_eq_true rfl

theorem throughRecord (e : Loaded l a) (z : RecordImage a)
    (rest : Children Arm64.State) (ready : BeforeRecord a m n c s)
    (data : RecordData a.b m count) :
    ∃ t m', Route engine os.profile a.b (recordChildren a rest)
        (recordPath rest.Log os.profile a.b count) s t ∧
      Active a t afterRecord n ∧ Appended a.b c count m m' ∧ RecordOnly a.b m m' ∧
      Installed os.profile a.b m' (bytes t.mem) (dataSlots a) := by
  obtain ⟨step,grant⟩ := enterRecord e ready
  obtain ⟨t,run,cert,unique⟩ := grant.run e z data rest
  obtain ⟨write,frame⟩ := grant.effect e z data run
  obtain ⟨m',effect,keep,slots⟩ := grant.controls.appendRecord e.geometry write frame
  have present : used os.profile .record := by unfold used;cases os <;> decide +kernel
  refine ⟨t,m',?_,ready.back e z data t run grant,effect,keep,slots⟩
  exact .append (.block step (callScope e Call.cryptoRecord))
    (.call .record present (congrArg some grant.pc) run cert unique)

end Quic.FramesOut.ARM64
