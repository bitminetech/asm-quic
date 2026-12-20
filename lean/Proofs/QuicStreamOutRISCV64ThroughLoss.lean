import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64LossPair

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 4500
set_option maxHeartbeats 600000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap .linuxRV} {d : Invocation} {q' : Quic.StreamOut.State}

theorem throughRetries (e : Loaded l a) (img : WriterImage a layout ring) (z : RemoveImage a)
    {calls : Nat} (steps : Retries a.b.q (originalView a.b (bytes a a.initial)) q q' calls)
    (src : DataAt l a s 654 q) (prior : Prior a.b.q q) (valid : ValidLoss a.b q) :
    ∃ t, ∃ log : List (Observation RetryLog), Route engine .linuxRV a.b (retryChildren a layout ring) log s t ∧
      RetryObserved a layout ring q log ∧
      cost (retryCost .linuxRV) log ≤ retryBudget a.b calls ∧ DataAt l a t 998 q' := by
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
      (resumed_prior (orig := bytes a a.initial) prior rfl) (resumed_valid valid _)
    let ans := frameResult a.b (bytes a a.initial) q (lossJob q)
    refine ⟨t,(lossRequest a.b (reply ans) log ++
        lossAdvance a q ans.report.1) ++ xs,
      (run.append move).append rest,.send pending obs ok seen,?_,result⟩
    rw [costAppend,costAppend]
    unfold ans
    unfold retryBudget at budget ⊢
    rw [Nat.succ_mul]
    omega

theorem throughLoss (e : Loaded l a) (img : WriterImage a layout ring) (z : RemoveImage a)
    (src : DataAt l a s 654 q) (prior : Prior a.b.q q) (valid : ValidLoss a.b q) :
    ∃ t, ∃ log : List (Observation RetryLog), Route engine .linuxRV a.b (retryChildren a layout ring) log s t ∧
      RetryObserved a layout ring q log ∧
      cost (retryCost .linuxRV) log ≤ 168*a.b.q.arena + 48*a.b.q.queue.written + 4908 ∧
      DataAt l a t 998 (resend a.b.q (originalView a.b (bytes a a.initial)) q q.losses.count) := by
  obtain ⟨calls,limit,steps⟩ := retryLoop prior.toWithin (originalView a.b (bytes a a.initial))
  obtain ⟨t,log,run,obs,bound,result⟩ := throughRetries e img z steps src prior valid
  refine ⟨t,log,run,obs,?_,result⟩
  have small := valid.1
  have le := Nat.mul_le_mul_right (24*a.b.q.arena + 8*a.b.q.queue.written + 714)
    (by omega : calls ≤ 5)
  unfold retryBudget at bound
  omega

end Quic.StreamOut.RISCV64
