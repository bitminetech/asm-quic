import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64LossPair

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 4500
set_option maxHeartbeats 600000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap os.profile} {d : Invocation os} {q' : Quic.StreamOut.State}

theorem throughRetries (e : Loaded l a) (img : WriterImage a layout ring) (z : RemoveImage a)
    {calls : Nat} (steps : Retries a.b.q (originalView a.b (bytes a.initial.mem)) q q' calls)
    (src : DataAt a s 828 q) (prior : Prior a.b.q q) (valid : ValidLoss a.b q) :
    ∃ t, ∃ log : List (Observation RetryLog), Route engine os.profile a.b (retryChildren a layout ring) log s t ∧
      RetryObserved a layout ring q log ∧
      cost (retryCost os.profile) log ≤ retryBudget a.b calls ∧ DataAt a t 1216 q' := by
  induction steps generalizing s with
  | empty q zero =>
    obtain ⟨u,head,next⟩ := testLoss e src
    rw [if_pos zero] at next
    obtain ⟨t,xs,run,obs,bound,out⟩ := throughFinish e img next prior
    let start : List (Observation RetryLog) := (lossCountLog a.b).map Observation.step
    refine ⟨t,start ++ retryLift xs,.append (.block head (lossCountScope e)) (retryLiftRoute run),.finish zero obs,?_,out⟩
    unfold start
    rw [costAppend,costSteps,retryLiftCost]
    have len : (lossCountLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
    simp only [retryBudget,Nat.zero_mul]
    omega
  | stop q pending failed =>
    obtain ⟨t,log,run,obs,bound,back⟩ := tryLoss e img src valid pending
    have no := retryStopped failed
    refine ⟨t,_,run,.stop pending obs no,?_,back.stopped no⟩
    simp only [retryBudget,Nat.one_mul]
    omega
  | @send q v out plan calls pending sent _ ih =>
    obtain ⟨u,log,run,obs,bound,back⟩ := tryLoss e img src valid pending
    obtain ⟨ok,eq⟩ := retrySent sent
    obtain ⟨w,move,amount,next⟩ := afterLoss e z layout ring prior valid pending back rfl ok
    rw [eq] at ih
    obtain ⟨t,xs,rest,seen,budget,result⟩ := ih next
      (resumed_prior (orig := bytes a.initial.mem) prior rfl) (resumed_valid valid _)
    let ans := frameResult a.b (bytes a.initial.mem) q (lossJob q)
    refine ⟨t,(lossRequest os.profile a.b (reply ans) log ++
        lossAdvance os.profile a.b q ans.report.1) ++ xs,
      (run.append move).append rest,.send pending obs ok seen,?_,result⟩
    rw [costAppend,costAppend]
    unfold ans
    unfold retryBudget at budget ⊢
    rw [Nat.succ_mul]
    omega

theorem throughLoss (e : Loaded l a) (img : WriterImage a layout ring) (z : RemoveImage a)
    (src : DataAt a s 828 q) (prior : Prior a.b.q q) (valid : ValidLoss a.b q) :
    ∃ t, ∃ log : List (Observation RetryLog), Route engine os.profile a.b (retryChildren a layout ring) log s t ∧
      RetryObserved a layout ring q log ∧
      cost (retryCost os.profile) log ≤ 168*a.b.q.arena + 48*a.b.q.queue.written + 4908 ∧
      DataAt a t 1216 (resend a.b.q (originalView a.b (bytes a.initial.mem)) q q.losses.count) := by
  obtain ⟨calls,limit,steps⟩ := retryLoop prior.toWithin (originalView a.b (bytes a.initial.mem))
  obtain ⟨t,log,run,obs,bound,result⟩ := throughRetries e img z steps src prior valid
  refine ⟨t,log,run,obs,?_,result⟩
  have small := valid.1
  have le := Nat.mul_le_mul_right (24*a.b.q.arena + 8*a.b.q.queue.written + 714)
    (by omega : calls ≤ 5)
  unfold retryBudget at bound
  omega

end Quic.StreamOut.ARM64
