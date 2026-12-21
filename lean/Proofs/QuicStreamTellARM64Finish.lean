import Proofs.QuicStreamTellPreRelease
import Proofs.QuicStreamTellARM64RunPeer
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

def closeLog (p : Profile) (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :=
  let u := afterCredit q state
  completionLog b (flags u) ++
    (if willRelease q state then
      (if flags u &&& 1 = 0 then replenishLog b q u else [])
    else finishZeroLog p b)

theorem closeBound (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :
    (closeLog os.profile b q state).length ≤ 40 := by
  have h := completionBound b (flags (afterCredit q state))
  have f := peerBound b q (afterCredit q state)
  have z := zeroLength (os := os) b
  simp only [closeLog,List.length_append]
  split
  · split
    · omega
    · rw [List.length_nil];omega
  · omega

theorem closeMasked (b : Buffers) (q : Request) (state : Quic.StreamTell.State) :
    closeLog os.profile b q.mask state.mask = closeLog os.profile b q state := rfl

def finishLog (a : Invocation os) (rest : Children Arm64.State) (q : Request)
    (state : Quic.StreamTell.State) (log : CreditLog) :=
  updateLog a rest log ++ (closeLog os.profile a.b q state).map Observation.step

theorem finishCost {log : CreditLog} (seen : CreditSeen a q state log) (rest : Children Arm64.State) (weight : rest.Log → Nat) :
    cost (Sum.elim List.length weight) (finishLog a rest q state log) ≤ 87 := by
  unfold finishLog
  erw [costAppend,costSteps]
  have eq : cost (Sum.elim List.length weight) (updateLog a rest log) = 4+log.length := by
    change 1 + (1 + (1 + (1 + (log.length + 0)))) = _
    omega
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.le_of_eq eq) (Nat.add_le_add_left seen.bound 4))
    (closeBound (os := os) a.b q state)) (by decide)

theorem finishPair {other : Invocation os} {log log' : CreditLog}
    (one : CreditSeen a q state log) (two : CreditSeen other q state log')
    (same : a.b = other.b) (links : a.calls = other.calls) :
    finishLog a rest q state log = finishLog other rest q state log' := by
  obtain rfl := one.pair two same links rfl rfl
  unfold finishLog updateLog creditLog
  rw [same]
  rfl

theorem runFinish (e : Loaded l a) (z : CreditImage a) (rest : Children Arm64.State)
    (act : Active a s (afterLate .ack))
    (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (ok : LoopReady a.b initial m start q state tx top) :
    ∃ log t, Route engine os.profile a.b (creditChildren a rest) (finishLog a rest q state log) s t ∧
      CreditSeen a q state log ∧
      ReleaseReady a.b initial (finishBytes a.b m q state) start q (beforeRelease q state) tx top ∧
      (if willRelease q state then Active a t releasePC ∧
        Installed os.profile a.b (finishBytes a.b m q state) (bytes t.mem) (staged a)
      else restores a t ∧ reg t 0 = 0 ∧ Unchanged os.profile a.b (finishBytes a.b m q state) (bytes t.mem)) := by
  obtain ⟨log,u,first,next,stored,ready,seen⟩ := runCredit e z rest act bank ok
  obtain ⟨v,test,scope,whereTo,afterTest⟩ := completion e next stored ready.fields
  change Active a v (if willRelease q state then
    (if flags (afterCredit q state) &&& 1 = 0 then peerPC else releasePC) else 1064) at whereTo
  simp only [finishLog,closeLog,finishBytes,beforeRelease,Bool.and_eq_true,decide_eq_true_eq]
  by_cases done : willRelease q state = true
  · rw [if_pos done] at whereTo
    simp only [done,if_true,true_and]
    by_cases peer : flags (afterCredit q state) &&& 1 = 0
    · rw [if_pos peer] at whereTo
      simp only [if_pos peer]
      obtain ⟨t,path,granted,active,posted,post⟩ := runPeer e whereTo afterTest ready
        ok.valid.streams ok.valid.peerDone ok.valid.peerLimit
      exact ⟨log,t,first.append (.block (test.append path) (scope.append granted)),seen,post,active,posted⟩
    · rw [if_neg peer] at whereTo
      simp only [if_neg peer,List.append_nil]
      exact ⟨log,v,first.append (.block test scope),seen,ready,whereTo,afterTest⟩
  · rw [if_neg done] at whereTo
    simp only [if_neg done,done,false_and,if_false]
    obtain ⟨t,last,abi,status,frame⟩ := throughZero e (creditChildren a rest) whereTo afterTest
    rw [List.map_append]
    exact ⟨log,t,first.append ((Route.block test scope).append last),seen,ready,abi,status,frame⟩

end Quic.StreamTell.ARM64
