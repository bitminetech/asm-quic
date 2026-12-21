import Proofs.QuicFramesOutARM64StageRecord
import Proofs.QuicFramesOutCryptoPlan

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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : Arm64.State}

noncomputable def commitTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :=
  (((stageRecordLog os.profile a.b).map Observation.step ++
    recordPath (Sum MarkLog α) os.profile a.b q.app.gate.referenceCount) ++
    (cryptoPointLog os.profile a.b).map Observation.step) ++
    (markPath α os.profile a.b a.calls .crypto).map (relabel (Sum.inr (α := RecordLog)))

theorem markOnly (α : Type) (a : Invocation os) (c : GateUse) :
    OnlyCalls (fun k => k = .mark) (markPath α os.profile a.b a.calls c) := by
  intro k x hit
  simp [markPath] at hit
  exact hit.1

theorem commitOnly (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :
    OnlyCalls (fun k => k = .record ∨ k = .mark) (commitTrace α a q) := by
  unfold commitTrace
  refine OnlyCalls.append (OnlyCalls.append (OnlyCalls.append (OnlyCalls.steps _ _) ?_)
    (OnlyCalls.steps _ _)) (OnlyCalls.reindex ?_ _)
  · intro k x hit
    simp [recordPath] at hit
    exact .inl hit.1
  · intro k x hit
    exact .inr (markOnly _ a _ k x hit)

theorem commitEqual {q' : Quic.FramesOut.State} (same : Same q q') {other : Invocation os}
    (buf : a.b = other.b) (calls : a.calls = other.calls) (α : Type) :
    commitTrace α a q = commitTrace α other q' := by
  unfold commitTrace
  rw [buf,calls,same.app.gate]

theorem commitCost {α : Type} (charge : α → Nat) (a : Invocation os) (q : Quic.FramesOut.State) :
    cost (recordCharge (markCharge charge)) (commitTrace α a q) ≤ 44 := by
  have first : (stageRecordLog os.profile a.b).length ≤ 15 := Nat.le_of_ble_eq_true rfl
  have point : (cryptoPointLog os.profile a.b).length ≤ 2 := Nat.le_of_ble_eq_true rfl
  have record := recordCost (markCharge charge) os.profile a.b q.app.gate.referenceCount
  have mark := markCost charge os.profile a.b a.calls .crypto
  simp only [commitTrace,costAppend,costSteps]
  rw [costRelabel (recordCharge (markCharge charge)) (markCharge charge) (Sum.inr (α := RecordLog)) (fun _ => rfl)]
  omega

theorem commitCrypto (e : Loaded l a) (z : RecordImage a) (flag : MarkImage a) (rest : Children Arm64.State)
    (before : PayloadDone a s q) (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine os.profile a.b (recordChildren a (markChildren a rest))
      (commitTrace rest.Log a q) s t ∧ Live a t 952 (crypto (readRequest a.b (bytes a.initial.mem)) q) := by
  obtain ⟨u,m,setup,ready,view,data⟩ := stageRecord e before go
  obtain ⟨v,m',record,h,write,frame,bank⟩ := throughRecord e z (markChildren a rest) ready data
  have next := view.recorded e.geometry (canRecord (q := q) go) write frame
  obtain ⟨w,point,args⟩ := cryptoPoint e h bank
  obtain ⟨t,m'',run,last,mark,word,out⟩ := throughMark e flag rest args next.packetFlags
  have result := next.elicited e.geometry mark word
  rw [assembled e.geometry sent go] at result
  have tail := run.liftCalls (d := recordChildren a (markChildren a rest)) Sum.inr
    (markOnly rest.Log a .crypto) (by rintro k rfl s t;exact Iff.rfl) (by rintro k rfl s t x h;exact h)
  refine ⟨t,.append (.append (.append (.block setup (stageRecordScope e)) record)
    (.block point (cryptoPointScope e))) tail,?_,m'',out,result⟩
  rw [← assembled e.geometry sent go]
  change Active a t 952 (payloadState a q).app.wire.length
  rw [payloadLength go]
  exact last

end Quic.FramesOut.ARM64
