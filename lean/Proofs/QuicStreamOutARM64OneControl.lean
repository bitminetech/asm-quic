import Proofs.QuicStreamOutARM64Commit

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

noncomputable def actionLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (c : Control) (n : Nat) (count : UInt64) : Action → List (Observation (ControlLog α))
  | .skip => []
  | .clear => (clearLog b c).map Observation.step
  | .gate => controlBytesLog (Sum RecordLog (Sum MarkLog α)) p b calls n c ++
      commitLog α p b calls c count

theorem actionCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p)
    (c : Control) (n : Nat) (count : UInt64) (act : Action) :
    cost (controlCharge charge) (actionLog α p b calls c n count act) ≤ 395 := by
  cases act
  · exact Nat.zero_le _
  · rw [actionLog,costSteps]
    cases c <;> exact Nat.le_of_ble_eq_true rfl
  · rw [actionLog,costAppend]
    exact Nat.add_le_add (controlBytesCost (recordCharge (markCharge charge)) p b calls n c)
      (commitCost charge p b calls c count)

noncomputable def controlLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (c : Control) (q : Quic.StreamOut.State) : List (Observation (ControlLog α)) :=
  selectLog (Sum PutLog (Sum RecordLog (Sum MarkLog α))) p b ring c q.flags q.wire.length ++
    actionLog α p b calls c q.wire.length q.gate.referenceCount (c.action q.flags (q.room b.q) q.gate)

theorem oneControl (e : Loaded l a) (z : GateImage a ring) (put : PutImage a)
    (recImage : RecordImage a) (mark : MarkImage a) (rest : Children Arm64.State)
    (c : Control) (h : Scheduled a s (guardEntry c) q) :
    let log := controlLog rest.Log os.profile a.b a.calls ring c q
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest) log s t ∧
      Scheduled a t (guardExit c .skip) (control a.b.q q c) ∧
      ∀ charge, cost (controlCharge charge) log ≤ 465 := by
  intro log
  obtain ⟨act,m,bank,view⟩ := h
  obtain ⟨v,pre,entry,slots,bound⟩ := selectControl e z
    (varintChildren a (recordChildren a (markChildren a rest))) c act bank (view.gate e.geometry)
    (currentFlags e bank view.flags) view.room
  have limit (charge : rest.Log → Nat) : cost (controlCharge charge) log ≤ 465 := by
    unfold log controlLog
    rw [costAppend]
    exact Nat.add_le_add (bound (varintCharge (recordCharge (markCharge charge))))
      (actionCost charge os.profile a.b a.calls c _ _ _)
  have ready : Scheduled a v (actionPC c (c.action q.flags (q.room a.b.q) q.gate)) q :=
    ⟨entry,m,slots,view⟩
  rw [control_action]
  cases decision : c.action q.flags (q.room a.b.q) q.gate <;> rw [decision] at ready
  · refine ⟨v,?_,ready,limit⟩
    unfold log controlLog
    rw [decision,actionLog,List.append_nil]
    exact pre
  · obtain ⟨rfl,_⟩ := Control.clearing decision
    obtain ⟨t,run,done⟩ := Scheduled.clear (c := .credit) e ring rest ready
    refine ⟨t,?_,done,limit⟩
    unfold log controlLog
    rw [decision,actionLog]
    exact .append pre run
  · obtain ⟨space,allowed⟩ := Control.emitting decision
    have fit : q.wire.length + c.reserve ≤ a.b.q.room := by
      unfold Quic.StreamOut.State.room at space
      have := view.room
      omega
    obtain ⟨mid,encoded,next⟩ := Scheduled.encode (c := c) e put ring rest ready fit
    obtain ⟨t,run,done⟩ := Scheduled.commit (c := c) e recImage mark ring rest next allowed
    refine ⟨t,?_,done,limit⟩
    unfold log controlLog
    rw [decision,actionLog]
    exact .append pre (.append encoded run)

end Quic.StreamOut.ARM64
