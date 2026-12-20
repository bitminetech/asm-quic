import Proofs.QuicStreamOutARM64ThroughPublish

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}

theorem Scheduled.clear (e : Loaded l a) (ring : Load os.profile)
    (rest : Children Arm64.State) (h : Scheduled a s (clearPC c) q) :
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest)
        ((clearLog a.b c).map Observation.step) s t ∧
      Scheduled a t (afterClear c) (q.clear c.bit) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨t,run,done,slots⟩ := clearControl e c act bank view.flags
  exact ⟨t,.block run (clearScope e c),done,_,slots,view.clear e.geometry c⟩

theorem Scheduled.encode (e : Loaded l a) (put : PutImage a) (ring : Load os.profile)
    (rest : Children Arm64.State) (h : Scheduled a s (emitAt c) q)
    (fit : q.wire.length + c.reserve ≤ a.b.q.room) :
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest)
        (controlBytesLog (Sum RecordLog (Sum MarkLog rest.Log)) os.profile a.b a.calls q.wire.length c) s t ∧
      Scheduled a t (encodedPC c) (encodedState a.b q c) := by
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨t,u,run,done,placed,slots⟩ := controlBytes e put ring (recordChildren a (markChildren a rest))
    c act bank (view.data e.geometry) fit
  refine ⟨t,run,?_,u,slots,view.encode e.geometry fit placed⟩
  simpa only [encodedState,List.length_append] using done

noncomputable def commitLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (c : Control) (count : UInt64) : List (Observation (ControlLog α)) :=
  let clear := (clearLog b c).map Observation.step
  let publish := publishLog α p b calls c count
  if c = .credit then publish ++ clear else clear ++ publish

theorem commitCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p)
    (c : Control) (count : UInt64) :
    cost (controlCharge charge) (commitLog α p b calls c count) ≤ 38 := by
  have length : (clearLog b c).length ≤ 5 := by cases c <;> exact Nat.le_of_ble_eq_true rfl
  have bound := publishCost charge p b calls c count
  simp only [commitLog]
  split <;> rw [costAppend,costSteps] <;> omega

theorem Scheduled.commit (e : Loaded l a) (recImage : RecordImage a)
    (mark : MarkImage a) (ring : Load os.profile) (rest : Children Arm64.State)
    (h : Scheduled a s (encodedPC c) (encodedState a.b q c))
    (allowed : MayElicit.allowed {q.gate with needsReference := 1} = true) :
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest)
        (commitLog rest.Log os.profile a.b a.calls c q.gate.referenceCount) s t ∧
      Scheduled a t (guardExit c .skip) (emitControl a.b.q q c) := by
  cases c
  · obtain ⟨v,clear,ready⟩ := Scheduled.clear (c := .reset) e ring rest h
    obtain ⟨t,publish,done⟩ := throughPublish (c := .reset) e recImage mark ring rest ready allowed
    exact ⟨t,.append clear publish,done⟩
  · obtain ⟨v,clear,ready⟩ := Scheduled.clear (c := .stop) e ring rest h
    obtain ⟨t,publish,done⟩ := throughPublish (c := .stop) e recImage mark ring rest ready allowed
    exact ⟨t,.append clear publish,done⟩
  · obtain ⟨v,publish,ready⟩ := throughPublish (c := .credit) e recImage mark ring rest h allowed
    obtain ⟨t,clear,done⟩ := Scheduled.clear (c := .credit) e ring rest ready
    exact ⟨t,.append publish clear,done⟩

end Quic.StreamOut.ARM64
