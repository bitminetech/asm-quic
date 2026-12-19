import Proofs.QuicOnStreamFrameRISCV64Route
import Proofs.QuicOnStreamFrameBaseline
import Expected.QuicOnStreamFrameRISCV64Machine


noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def middle (a : Invocation) (o : Owned a.input) (ms : List SegmentAdd.Move) :=
  if a.input.size.stop < StreamRead.streamLimit then
    (issueLog a.b).map Observation.step ++ [.peer (peerLog a)] ++ branch a o ms
  else (rejectLog a.b).map Observation.step

def history (a : Invocation) (o : Owned a.input) (ms : List SegmentAdd.Move) :=
  (pushLog a.b).map Observation.step ++ (sumLog a.b).map Observation.step ++
    (rangeLog a).map Observation.step ++ middle a o ms ++ (finishLog a.b).map Observation.step

theorem branchBound (a : Invocation) (o : Owned a.input) {ms} (x : Affordable a o ms) :
    cost (branch a o ms) ≤ 128 + SegmentAdd.Registered.fuel (segmentInput o) := by
  have lim := creditBound a
  have clipping (z : Bool) : (clipLog a.b (location a.input 312) z).length ≤ 12 := by
    cases z <;> apply Nat.le_of_ble_eq_true <;> rfl
  have clipSize := clipping (decide (a.input.size.offset < Registered.start a.input))
  unfold branch
  by_cases z : (resolved a.input).offset = 0
  · rw [if_pos z,List.append_nil,cost_steps]
    simp [checkLog] <;> omega
  rw [if_neg z]
  by_cases bit : already a.input = true
  · rw [if_pos bit,List.append_nil,cost_append,cost_steps,cost_steps]
    simp [checkLog,guardLog] <;> omega
  rw [if_neg bit,validation]
  by_cases ok : creditError a.input = 0#64
  · rw [if_pos ok,payload]
    by_cases empty : a.input.size.stop ≤ Registered.start a.input
    · rw [if_pos empty,List.append_nil]
      simp only [cost_append,cost_steps,cost_one,Observation.cost,checkLog,guardLog,prepareLog,
      stageLog,wireLog,decisionLog,List.length_append,List.length_cons,List.length_nil]
      omega
    have fit := x ⟨⟨z,show already a.input = false by simpa using bit⟩,
      (creditOK a.input).mp ok⟩ (Nat.lt_of_not_ge empty)
    rw [if_neg empty,changes]
    simp only [packLog,segmentCallLog,jumpLog,cost_append,cost_steps,cost_one,Observation.cost,checkLog,guardLog,prepareLog,
      stageLog,wireLog,decisionLog,List.length_append,List.length_cons,List.length_nil]
    omega
  rw [if_neg ok,List.append_nil]
  simp only [cost_append,cost_steps,cost_one,Observation.cost,checkLog,guardLog,prepareLog,
      stageLog,wireLog,decisionLog,List.length_append,List.length_cons,List.length_nil]
  omega

theorem middleRun (e : Loaded load a) (lease : Lease a) (segment : SegmentLease a)
    (limits : LimitLease a) (o : Owned a.input) {ms} (plan : Scheduled o ms)
    (c : Prepared a s) (p : At (a := a) load s (rangePC a)) :
    ∃ t, Route engine .linuxRV a.b (children a) (middle a o ms) s t ∧
      cost (middle a o ms) ≤ PeerStream.Registered.loopBudget a.input.peer.layout 0 +
        9*a.input.peer.layout.count + 352 + SegmentAdd.Registered.fuel (segmentInput o) ∧
      Exiting a t ∧ Published o (bytes a t) := by
  unfold rangePC at p
  unfold middle
  by_cases small : a.input.size.stop < StreamRead.streamLimit
  · rw [if_pos small] at p ⊢
    obtain ⟨v,call,look⟩ := issue e c p
    obtain ⟨w,m,peer,bound,done,h⟩ := child e lease look
    obtain ⟨z,path,fit,exit,answer⟩ := handle e segment limits o (resumed e look done) h small plan
    refine ⟨z,((Route.block call (issueLogScope e)).append peer).append path,?_,exit,answer⟩
    have charge := branchBound a o fit
    simp only [cost_append,cost_steps,cost_one,Observation.cost,issueLog,List.length_cons,List.length_nil]
    omega
  rw [if_neg small] at p ⊢
  obtain ⟨t,run,exit,answer⟩ := reject e c p o small
  refine ⟨t,.block run (rejectLogScope e),?_,exit,answer⟩
  rw [cost_steps]
  simp [rejectLog] <;> omega

theorem totalFramed (e : Loaded load a) (lease : Lease a) (segment : SegmentLease a)
    (limits : LimitLease a) (o : Owned a.input) (ms : List SegmentAdd.Move) (plan : Scheduled o ms) :
    ∃ t m, Done 0 a m t ∧ Completed machine ⟨a,o⟩ t (history a o ms) := by
  obtain ⟨u,save,pushed⟩ := push_all e
  obtain ⟨v,read,base,pc,carry⟩ := sum e pushed
  obtain ⟨w,choosePath,ready,atRange⟩ := choose e base pc carry
  obtain ⟨z,path,bound,exit,answer⟩ := middleRun e lease segment limits o plan ready atRange
  obtain ⟨t,back,ret,mem⟩ := finish e exit
  have prefixPath := ((Route.block (c := children a) save (pushLogScope e)).append
    (.block read (sumLogScope e))).append (.block choosePath (rangeScope e))
  have full := (prefixPath.append path).append (.block back (finishScope e))
  have same : Outcome o (view (bytes a t) a.b.state) := by rw [mem]; exact answer.arena
  have code := answer.code
  have offset := answer.slot
  rw [← mem] at code offset
  refine ⟨t,_,ret,full,ret.pc,⟨ret.status,same,?_,?_⟩,ret.frame.2,ret.abi,?_⟩
  · unfold outputWord
    rw [Nat.add_zero]
    exact code
  · unfold wordAt at offset
    rw [e.geometry.answerWords.2.2.1] at offset
    exact offset
  · change cost _ ≤ PeerStream.Registered.loopBudget a.input.peer.layout 0 +
      9*a.input.peer.layout.count + 512 + SegmentAdd.Registered.fuel (segmentInput o)
    have rangeSize : (rangeLog a).length ≤ 10 := by
      unfold rangeLog
      split <;> apply Nat.le_of_ble_eq_true <;> rfl
    simp only [history,cost_append,cost_steps,pushLog,sumLog,finishLog,resetLog,exitLog,
      List.length_append,List.length_cons,List.length_nil]
    omega

theorem total (e : Loaded load a) (lease : Lease a) (segment : SegmentLease a)
    (limits : LimitLease a) (o : Owned a.input) (ms : List SegmentAdd.Move) (plan : Scheduled o ms) :
    ∃ t, Completed machine ⟨a,o⟩ t (history a o ms) := by
  obtain ⟨t,_,_,done⟩ := totalFramed e lease segment limits o ms plan
  exact ⟨t,done⟩

end Quic.OnStreamFrame.RISCV64
