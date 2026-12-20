import Expected.QuicStreamFrameX86Images
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Recover

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q}

abbrev Trace := List (Observation (Nested MarkLog))

def markSteps (p : Profile) (b : Buffers) (calls : Calls p) : Trace :=
  (markEntryLog p b).map Observation.step ++
    [.nested .mark (.inr (.inr (.inr (.inr (.inr (markLog p b calls))))))] ++
    (recoverLog p b).map Observation.step

theorem markStepsCost (p : Profile) (b : Buffers) (calls : Calls p) :
    cost (nestedCost p List.length) (markSteps p b calls) ≤ 10 := by
  cases p <;> exact Nat.le_of_ble_eq_true rfl

theorem throughMark (e : Loaded l a) (img : Images a ring) (h : AfterAdd a fit s) :
    ∃ t, Route engine os.profile a.b (children img) (markSteps os.profile a.b a.calls) s t ∧ ToReport a fit t := by
  obtain ⟨u,path,live⟩ := enterMark e img.mark.target h
  obtain ⟨t,run,proof,unique,post⟩ := live.run e img.mark
  have done := live.back e post
  obtain ⟨v,last,ready⟩ := recoverCounts e done
  refine ⟨v,(.append (.append (.block path (markEntryScope e)) ?_) (.block last (recoverScope e))),ready⟩
  exact .call .mark (Call.elicit.present _) (congrArg some live.pc) ⟨rfl,run⟩ proof
    (fun v other => unique v other.2)

def successLog (p : Profile) (b : Buffers) (calls : Calls p) (fit : representable b.q) (pre : Trace) : Trace :=
  sentLog p b (pre ++ appendLog MarkLog p b fit ++ markSteps p b calls)

theorem successCost (p : Profile) (b : Buffers) (calls : Calls p) (fit : representable b.q) (pre : Trace) :
    cost (nestedCost p List.length) (successLog p b calls fit pre) ≤
      cost (nestedCost p List.length) pre + 170 := by
  apply Nat.le_trans (sentCost p b _ _)
  rw [costAppend,costAppend]
  have h := appendCost (List.length (α := Elicit.Registered.TraceEvent)) p b fit
  have k := markStepsCost p b calls
  rw [Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add h (Nat.add_le_add k (Nat.le_refl 20))) _

theorem finishReadSuccess (e : Loaded l a) (img : Images a ring) {pre : Trace}
    (head : Route engine os.profile a.b (children img) pre a.initial s)
    (checked : CheckedReader a fit s 0) (reach : reachesReader a.b.q fit) :
    ∃ t, Complete a (children img) (successLog os.profile a.b a.calls fit pre) t := by
  obtain ⟨u,first,h⟩ := throughAdd e ring img.add (markChildren a) checked reach
  obtain ⟨v,last,w⟩ := throughMark e img h
  exact finishSent e ((head.append first).append last) w

end Quic.StreamFrame.X86_64
