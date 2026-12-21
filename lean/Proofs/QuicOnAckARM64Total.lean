import Proofs.QuicOnAckARM64PostPublic
import Proofs.QuicOnAckARM64ScansCost
import Proofs.QuicOnAckOutside

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.DetectLoss.Registered (Ring)
variable {ring : Ring} {count : Nat} {x : DetectLoss.Expected.Input} {w : Bytes}


def original (a : Invocation os) := (bytes a.initial.mem)

def Shown (a : Invocation os) (d : Batch) (x : DetectLoss.Expected.Input) (es : Trace) : Prop :=
  let m := original a
  if d.q.count = 0 then es = (emptyLog a).map Observation.step else
    ∃ early u late, SentTrace (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a d.q d.ranges d.ring d.rows
      (d.marked a.b m) (largest a.b m) 0 d.rows early ∧
      d.retired a.b m u ∧
      PostShown a d.q d.ring d.rows.length x (snapshot a.b m) (d.evidence a.b m) u late ∧
      es = scansLog (Sum SampleLog (Sum DetectLog (Sum GrowthLog (Sum TidyLog TimerEvents)))) a d.q d.k d.ranges d.hist early ++ late

structure Checked (a : Invocation os) (d : Batch) (x : DetectLoss.Expected.Input) (y : GoneEnv a)
    (env : DetectEnv a) (es : Trace) (t : Arm64.State) : Prop where
  run : First engine os.profile a.b (children a y env) a.initial t
  unique : ∀ u, First engine os.profile a.b (children a y env) a.initial u → t = u
  fetched : Route engine os.profile a.b (children a y env) es a.initial t
  effect : ∃ out, d.result a.b (original a) x out ∧ Complete a t out
  frame : ∀ v, untouched os.profile a.b v → (bytes t.mem) v.toNat = original a v.toNat
  shown : Shown a d x es
  bound : cost charge es ≤ d.budget os.profile a.b x

theorem total (e : Loaded l a) (code : Code a) (y : GoneEnv a) (env : DetectEnv a)
    (d : Batch) (data : d.Valid os.profile a.b (original a) x) :
    ∃ es t, Checked a d x y env es t := by
  by_cases zero : d.q.count = 0
  · obtain ⟨t,route,run,only,done⟩ := empty e data.1 zero (children a y env)
    refine ⟨_,t,run,only,route,⟨original a,?_,done⟩,fun _ h => done.2.2.2 _ h.2,?_,?_⟩
    · rw [Batch.result,if_pos zero]
    · simp only [Shown,if_pos zero];rfl
    · erw [costSteps]
      have := emptyBudget a
      unfold Batch.budget
      omega
  have store := data.2 zero
  obtain ⟨early,u,s,beginning,seen,prior,view,_,_,next⟩ :=
    scans e code.space code.record code.gone y (sampleChildren a (detectChildren env (growthChildren a (tidyChildren a (timerChildren a))))) data.1 zero store.fit d.k
      store.first store.space store.pairs store.history store.sent
  have node := (prior.remaining e.geometry store.sent).node
  obtain ⟨late,out,t,tail,effect,shown,bound,done⟩ :=
    postRun e code y env next (d.stamped _ _) store.space node view (store.later u prior)
  have route := beginning.append tail
  obtain ⟨run,only⟩ := route.complete e.geometry.separate deterministic (congrArg some done.1.1)
  have result : d.result a.b (original a) x out := by
    rw [Batch.result,if_neg zero]
    exact ⟨u,prior,effect⟩
  refine ⟨_,t,run,only,route,⟨out,result,done⟩,?_,?_,?_⟩
  · exact fun v h => (done.2.2.2 v h.2).trans (Batch.outside data e.geometry result h.1)
  · simp only [Shown,if_neg zero]
    exact ⟨early,u,late,seen,prior,shown,rfl⟩
  · have start := scansBound (a := a) (k := d.k) (hist := d.hist) seen
    refine Nat.le_trans (costPair start bound) ?_
    unfold Batch.budget
    omega

end Quic.OnAck.ARM64
