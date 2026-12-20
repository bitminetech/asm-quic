import Proofs.QuicStreamOutFinish
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64ClearRetry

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

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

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

variable {layout : WriterMap .linuxRV}

def AfterFin (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : FinNext → Prop
  | .more u => DataAt l a t 772 u
  | .done u => DataAt l a t 998 u

def testFinLog (b : Buffers) : List (Observation WriterLog) :=
  (retryFlagLog b).map Observation.step ++ (checkEndLog b).map Observation.step

def sentFinLog (b : Buffers) (kind : Reply) (log : WriterLog) :=
  let prefixLog := testFinLog b ++ (selectRetryLog b).map Observation.step ++
    attemptLog b .finish kind log
  if kind = .sent then prefixLog ++ (clearRetryLog b).map Observation.step else prefixLog

inductive FinObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (q : Quic.StreamOut.State) : List (Observation WriterLog) → Prop where
  | absent (no : q.has 128 ≠ true) :
      FinObserved a layout ring q ((retryFlagLog a.b).map Observation.step)
  | early (lost : q.has 128 = true) (before : q.sent < a.b.q.queue.written) :
      FinObserved a layout ring q (testFinLog a.b)
  | attempt {log : WriterLog} (lost : q.has 128 = true) (endReached : a.b.q.queue.written ≤ q.sent)
      (observed : WriterObserved a layout ring q (retryFin a.b) log) :
      FinObserved a layout ring q (sentFinLog a.b
        (reply (frameResult a.b (bytes a a.initial) q (retryFin a.b))) log)

theorem sentFinCost {kind : Reply} {log : WriterLog}
    (budget : cost (writerCost .linuxRV) (attemptLog a.b .finish kind log) ≤
      24*a.b.q.arena + 8*(retryFin a.b).count + 636) :
    cost (writerCost .linuxRV) (sentFinLog a.b kind log) ≤ 24*a.b.q.arena + 650 := by
  have n : (retryFin a.b).count = 0 := rfl
  have first : (retryFlagLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have second : (checkEndLog a.b).length = 3 := rfl
  have third : (selectRetryLog a.b).length = 5 := rfl
  have last : (clearRetryLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  simp only [sentFinLog,testFinLog]
  split <;> simp only [costAppend,costSteps] <;> omega

theorem throughFin (e : Loaded l a) (img : WriterImage a layout ring)
    (src : DataAt l a s 726 q) :
    ∃ t log, Route engine .linuxRV a.b (writerChild a layout ring) log s t ∧
      FinObserved a layout ring q log ∧ cost (writerCost .linuxRV) log ≤ 24*a.b.q.arena + 650 ∧
      AfterFin l a t (finNext a.b (bytes a a.initial) q) := by
  obtain ⟨u,head,check⟩ := checkFinLost e (writerChild a layout ring) src
  unfold finNext
  by_cases lost : q.has 128 = true
  case neg =>
    rw [if_neg lost] at check
    rw [if_neg (fun h => lost h.1)]
    refine ⟨u,_,head,.absent lost,?_,check⟩
    erw [costSteps]
    have h : (retryFlagLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    omega
  rw [if_pos lost] at check
  obtain ⟨v,test,next,last⟩ := checkEnd e check
  have first : Route engine .linuxRV a.b (writerChild a layout ring) (testFinLog a.b) s v :=
    .append head (.block test (checkEndScope e))
  by_cases before : q.sent < a.b.q.queue.written
  · rw [if_pos before] at next
    rw [if_neg (fun h => Nat.not_le_of_gt before h.2)]
    refine ⟨v,_,first,.early lost before,?_,next⟩
    rw [testFinLog,costAppend,costSteps,costSteps]
    have h : (retryFlagLog a.b).length ≤ 3 := Nat.le_of_ble_eq_true rfl
    have j : (checkEndLog a.b).length = 3 := rfl
    omega
  have full := Nat.le_of_not_gt before
  rw [if_neg before] at next
  rw [if_pos ⟨lost,full⟩]
  obtain ⟨w,m,path,selected,data⟩ := selectRetry e next last
  obtain ⟨t,log,run,obs,costBound,returned⟩ := throughAttempt e img selected data
    (by change 0 < 2^64;decide)
  have steps := (first.append (.block path (selectRetryScope e))).append run
  let ans := frameResult a.b (bytes a a.initial) q (retryFin a.b)
  have seen := FinObserved.attempt lost full obs
  have bound := sentFinCost (a := a) costBound
  by_cases sent : reply ans = .sent
  · have again := returned.next
    change DataAt l a t (responsePC .finish (reply ans))
      (afterFrame a.b q (retryFin a.b) ans) at again
    rw [responsePC,if_pos sent,rejoinPC] at again
    obtain ⟨out,clear,final⟩ := clearRetry e again
    refine ⟨out,_,?_,seen,bound,?_⟩
    · simp only [sentFinLog,show reply (frameResult a.b (bytes a a.initial) q (retryFin a.b)) = .sent from sent,if_true] at steps ⊢
      exact steps.append (.block clear (clearRetryScope e))
    · rw [postRetry,if_pos sent]
      exact final
  · refine ⟨t,_,?_,seen,bound,?_⟩
    · unfold sentFinLog
      dsimp only
      rw [if_neg sent]
      exact steps
    · rw [postRetry,if_neg sent]
      exact returned.stopped sent

end Quic.StreamOut.RISCV64
