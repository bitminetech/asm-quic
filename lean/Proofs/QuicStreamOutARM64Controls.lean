import Proofs.QuicStreamOutLift
import Proofs.QuicStreamOutARM64OneControl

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

noncomputable def controlsLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (q : Quic.StreamOut.State) : List (Observation (ControlLog α)) :=
  let reset := control b.q q .reset
  let stop := control b.q reset .stop
  controlLog α p b calls ring .reset q ++
    (controlLog α p b calls ring .stop reset ++ controlLog α p b calls ring .credit stop)

theorem controlPublic (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) (k : Control) {q v : Quic.StreamOut.State} (same : ControlPublic q v) :
    controlLog α p b calls ring k q = controlLog α p b calls ring k v := by
  simp only [controlLog,Quic.StreamOut.State.room,same.flags,same.length,same.gate]

theorem controlsPublic (α : Type) (p : Profile) (b : Buffers) (calls : Calls p)
    (ring : Load p) {q v : Quic.StreamOut.State} (same : ControlPublic q v) :
    controlsLog α p b calls ring q = controlsLog α p b calls ring v := by
  have reset := same.next b.q .reset
  have stop := reset.next b.q .stop
  simp only [controlsLog]
  rw [controlPublic _ _ _ _ _ _ same,controlPublic _ _ _ _ _ _ reset,
    controlPublic _ _ _ _ _ _ stop]

theorem runControls (e : Loaded l a) (z : GateImage a ring) (put : PutImage a)
    (recImage : RecordImage a) (mark : MarkImage a) (rest : Children Arm64.State)
    (h : Scheduled a s (guardEntry .reset) q) :
    let log := controlsLog rest.Log os.profile a.b a.calls ring q
    ∃ t, Route engine os.profile a.b (controlChildren a ring rest) log s t ∧
      Scheduled a t (guardExit .credit .skip) (controls a.b.q q) ∧
      ∀ charge, cost (controlCharge charge) log ≤ 1395 := by
  intro log
  obtain ⟨v,reset,first,cr⟩ := oneControl e z put recImage mark rest .reset h
  obtain ⟨w,stop,next,cs⟩ := oneControl e z put recImage mark rest .stop first
  obtain ⟨t,credit,last,cc⟩ := oneControl e z put recImage mark rest .credit next
  refine ⟨t,.append reset (.append stop credit),last,?_⟩
  intro charge
  unfold log controlsLog
  dsimp only
  rw [costAppend,costAppend]
  exact Nat.add_le_add (cr charge) (Nat.add_le_add (cs charge) (cc charge))

end Quic.StreamOut.ARM64
