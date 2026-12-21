import Proofs.QuicConnTellARM64Return
import Proofs.QuicConnTellARM64Body
import Proofs.QuicConnTellReport

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


variable {z : VisitLinks os.profile} {j : NoticeSite} {m t : Bytes}
    {slots : List (Nat × Address)} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat} {top : StreamFree.Shape}
    {v : Arm64.State}


def beforeLog (p : Profile) (b : Buffers) : List Event :=
  firstEvent b :: initLog p b

def afterLog (p : Profile) (b : Buffers) : List Event :=
  zeroLog b ++ restoreLog p b

theorem savedSpace (s : Arm64.State) : Space os.profile (saved s) := by
  constructor <;> intro d h <;> simp [saved] at h
  all_goals rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases os <;> decide

def script (os : OS) (b : Buffers) (q : Request) (c : Cursor) (xs : List Stream)
    (tx : Nat → List Nat) (top : StreamFree.Shape) : Script :=
  .seq (.steps (beforeLog os.profile b)) (.seq (.steps (setupLog b))
    (.seq (bodyScript b q c xs tx top) (.steps (afterLog os.profile b))))

theorem Segment.scalar {events : List Event} {n : Nat}
    (run : Route engine os.profile a.b (allCalls a z) (events.map Observation.step) s v)
    (len : events.length ≤ n) : Segment a z (.steps events) n s v := by
  refine ⟨events.map Observation.step,run,?_,?_⟩
  · rw [Seen]
  · rw [costSteps];exact len

theorem complete (e : Loaded l a) (image : Images a z)
    (input : Inputs a.b (bytes a.initial.mem) xs tx)
    (rq : readRequest a.b (bytes a.initial.mem) = q) (cur : readCursor a.b (bytes a.initial.mem) = c) :
    ∃ v dst, Segment a z (script os a.b q.mask c (xs.map Stream.mask) tx (StreamFree.shape input.heap))
      (executionBudget tx xs) a.initial v ∧ restores a v ∧ reg v 0 = 0 ∧
      Installed os.profile a.b dst (bytes v.mem) (saved a.initial) ∧
      Reported os.profile a.b a.calls z (bytes a.initial.mem) dst q c xs tx (plan q c) := by
  obtain ⟨s,t,enter,init,bank,act⟩ := setup e input.conn (allCalls a z)
  obtain ⟨u,dst,run,au,bu,report⟩ := body e image act input rq cur bank (savedSpace _)
  obtain ⟨v,back,abi,zero,mem⟩ := completeReturn e (allCalls a z) au ⟨bu.value⟩
  have pre : (beforeLog os.profile a.b).length ≤ 32 := by simp [beforeLog,initLog]
  have mid : (setupLog a.b).length ≤ 16 := by simp [setupLog]
  have post : (afterLog os.profile a.b).length ≤ 32 := by simp [afterLog,zeroLog,restoreLog]
  have start := Segment.scalar enter pre
  have initial := Segment.steps (z := z) init (setupScope e) mid
  have finish : Segment a z (.steps (afterLog os.profile a.b)) 32 u v := by
    apply Segment.scalar _ post
    rw [afterLog,List.map_append]
    exact back
  refine ⟨v,dst,?_,abi,zero,?_,report⟩
  · exact (start.append (initial.append (run.append finish))).weaken (by unfold executionBudget;omega)
  · rw [mem];exact bu

end Quic.ConnTell.ARM64
