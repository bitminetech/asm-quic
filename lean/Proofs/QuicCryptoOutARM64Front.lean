import Proofs.QuicCryptoOutBaseline
import Proofs.QuicCryptoOutARM64Install
import Proofs.QuicCryptoOutDecision
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def allocationLog (os : OS) (b : Buffers) (x : Input) :=
  (((packLog os b ++ launchLog b).map Observation.step ++
    [.alloc (allocEvents os b (choiceInfo x.arena room))]) ++
    (replyLog b).map Observation.step) ++
    (if x.allocation.payload = 0 then exhaustedLog b ++ exitLog b
      else installLog b x.request.slot).map Observation.step

def frontLog (os : OS) (b : Buffers) (x : Input) :=
  let first := (checkLog b x).map Observation.step
  if x.Enough then
    if x.payload = 0 then first ++ allocationLog os b x else first
  else first ++ (rejectLog b ++ exitLog b).map Observation.step

theorem frontPublic (os : OS) (b : Buffers) {x y : Input} (h : Public x y) :
    frontLog os b x = frontLog os b y := by
  unfold frontLog allocationLog
  simp only [publicCheck b h,h.capacity,h.payload,h.pointer,h.choice,h.request]

inductive Front (a : Invocation os) (t : State) : Prop where
  | finish (stop : ¬ a.x.Proceed)
      (r : Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state t)
  | send (r : Prepared a t)

theorem checksLength (b : Buffers) (x : Input) : (checkLog b x).length ≤ 50 := by
  unfold checkLog
  dsimp only
  split
  · apply Nat.le_of_ble_eq_true;rfl
  · split
    · apply Nat.le_of_ble_eq_true;rfl
    · split <;> apply Nat.le_of_ble_eq_true <;> rfl

theorem frontBound (os : OS) (b : Buffers) (x : Input)
    (budget : x.Enough → x.payload = 0 → (allocEvents os b (choiceInfo x.arena room)).length ≤ 1400) :
    cost (frontLog os b x) ≤ 1510 := by
  have check := checksLength b x
  unfold frontLog
  dsimp only
  split
  next good =>
    split
    next empty =>
      have bound := budget good empty
      unfold allocationLog
      simp only [cost_append,cost_steps,cost_one,Observation.cost]
      have first : (packLog os b ++ launchLog b).length ≤ 12 := by apply Nat.le_of_ble_eq_true;rfl
      have next : (replyLog b).length ≤ 10 := by apply Nat.le_of_ble_eq_true;rfl
      have last : (if x.allocation.payload = 0 then exhaustedLog b ++ exitLog b
          else installLog b x.request.slot).length ≤ 30 := by
        split <;> apply Nat.le_of_ble_eq_true <;> rfl
      omega
    next =>
      rw [cost_steps];omega
  next =>
    rw [cost_append,cost_steps,cost_steps]
    have last : (rejectLog b ++ exitLog b).length ≤ 30 := by apply Nat.le_of_ble_eq_true;rfl
    omega

theorem provision (e : Loaded load a) (c : Active a s 84) (good : a.x.Enough)
    (missing : a.x.payload = 0) :
    ∃ z, Route engine os.profile a.b (children a) (allocationLog os a.b a.x) s z ∧
      (allocEvents os a.b (choiceInfo a.x.arena room)).length ≤ 1400 ∧ Front a z := by
  obtain ⟨u,r0,c0⟩ := pack e c
  obtain ⟨v,r1,c1⟩ := launch e c0
  obtain ⟨w,h⟩ := allocate e c1.ready c1.stage
  have before : Route engine os.profile a.b (children a)
      ((packLog os a.b ++ launchLog a.b).map Observation.step) s v :=
    .block (r0.append r1) ((packScope e).append (launchScope e))
  obtain ⟨y,r2,c2⟩ := reply e (h.resume e c1)
  have path := (before.append (h.path e c1.ready)).append (.block r2 (replyScope e))
  unfold allocationLog
  by_cases failed : a.x.allocation.payload = 0
  · rw [if_pos failed] at c2 ⊢
    obtain ⟨z,r3,c3⟩ := depleted e c2 good missing failed
    exact ⟨z,path.append (.block r3 ((exhaustedScope e).append (exitScope e))),
      h.bound,.finish (Input.noBuffer missing failed) c3⟩
  · rw [if_neg failed] at c2 ⊢
    obtain ⟨z,r3,c3⟩ := install e c2 good missing failed
    exact ⟨z,path.append (.block r3 (installScope e)),h.bound,.send c3⟩

theorem runFront (e : Loaded load a) :
    ∃ z, Route engine os.profile a.b (children a) (frontLog os a.b a.x) a.initial z ∧
      cost (frontLog os a.b a.x) ≤ 1510 ∧ Front a z := by
  obtain ⟨s,path,grants,arrival⟩ := checkEntry e
  have first : Route engine os.profile a.b (children a)
      ((checkLog a.b a.x).map Observation.step) a.initial s := .block path grants
  have estimate := frontBound os a.b a.x
  unfold frontLog at estimate ⊢
  dsimp only at estimate ⊢
  cases arrival with
  | reject st failed =>
    have no : ¬ a.x.Enough := by
      intro h
      have status := congrArg Outcome.status failed
      rw [Input.answer_cases,if_pos (a.x.enough_iff.mp h)] at status
      split at status
      · split at status
        · exact (by decide : (2 : Nat) ≠ 1) status
        · exact (by decide : (0 : Nat) ≠ 1) status
      · exact (by decide : (0 : Nat) ≠ 1) status
    rw [if_neg no] at estimate ⊢
    obtain ⟨t,last,done⟩ := rollbackExit e st failed
    exact ⟨t,first.append (.block last ((rejectScope e).append (exitScope e))),
      estimate (fun h => (no h).elim),.finish (fun h => no h.1) done⟩
  | allocate st good missing =>
    rw [if_pos good,if_pos missing] at estimate ⊢
    obtain ⟨t,last,bound,done⟩ := provision e st good missing
    exact ⟨t,first.append last,estimate (fun _ _ => bound),done⟩
  | existing st good present =>
    rw [if_pos good,if_neg present] at estimate ⊢
    exact ⟨s,first,estimate (fun _ h => (present h).elim),.send (reuseBuffer e st good present)⟩

end Quic.CryptoOut.ARM64
