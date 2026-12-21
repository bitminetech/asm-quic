import Proofs.QuicFrameAckARM64Empty
import Proofs.QuicFrameAckARM64PairCall
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)


def extraReadLog (a : Invocation os) (rest : Children Arm64.State) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) :=
  (extraGuardLog os a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (extraStageLog os a.b cur wire).map Observation.step ++
        ([.step (callEvent a.b .extra),
          .nested .pair (.inr (.inr (.inr (.inl (pairLog os.profile a.b wire)))))] ++
         (extraStatusLog os a.b).map Observation.step)

theorem extraRead (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a) (rest : Children Arm64.State)
    {q : Input} {u0 : Arm64.State} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 324)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))) (extraReadLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (pairLog os.profile a.b wire).length ≤ 240) ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      reg t 25 = reg u0 25 ∧
      reg t 26 = reg u0 26 ∧
      match V2.reference wire with
      | .error _ => Active a q t 424 ∧ Working os.profile a.b m (bytes t.mem) xs ys
      | .ok (n,gap,len,_) => Active a q t 412 ∧
          Working os.profile a.b m (bytes t.mem)
            ((136,BitVec.ofNat 64 n)::(128,BitVec.ofNat 64 len)::(120,BitVec.ofNat 64 gap)::((144,cur)::xs)) ys := by
  obtain ⟨u,path,ready,same,src,dst,a0,a1,a2,a3,a4⟩ := extraGuard e act cursor stop
  have stage : Working os.profile a.b m (bytes u.mem) xs ys := by rw [same];exact bank
  have run : Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      ((extraGuardLog os a.b).map Observation.step) u0 u := .block path (extraGuardScope e)
  simp only [seg.done] at ready
  unfold extraReadLog
  by_cases empty : wire.length = 0
  · rw [if_pos empty,List.append_nil]
    rw [if_pos empty] at ready
    have no : V2.reference wire = .error 2 := by rw [List.length_eq_zero_iff.mp empty];rfl
    rw [no]
    exact ⟨u,run,fun h => (h empty).elim,a0,a1,a2,a3,a4,ready,stage⟩
  rw [if_neg empty]
  rw [if_neg empty] at ready
  obtain ⟨v,copy,go,staged,stores,inp,cap,result,b0,b1,b2,b3,b4⟩ :=
    extraStage e (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))) seg empty ready stage away src dst
  have off : sharedOffset os.profile = 96 := by cases os <;> rfl
  have apart : ∀ j ∈ ((144,cur)::xs).map Prod.fst, sharedOffset os.profile + 48 ≤ j ∨ j+8 ≤ sharedOffset os.profile+24 := by
    rw [off]
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    all_goals first | decide | have := away j hj;omega
  obtain ⟨w,call,back,reply,c0,c1,c2,c3,c4,limit⟩ :=
    pairCall e d z rest (wire := wire) go staged apart stores inp cap result
  unfold PairResult at reply
  cases parsed : V2.reference wire with
  | error _ =>
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,d0,d1,d2,d3,d4⟩ := extraStatus e back (value := 2) reply.2.1
    rw [if_neg (by decide)] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (extraStatusScope e)))),fun _ => limit,
      d0.trans (c0.trans (b0.trans a0)),
      d1.trans (c1.trans (b1.trans a1)),
      d2.trans (c2.trans (b2.trans a2)),
      d3.trans (c3.trans (b3.trans a3)),
      d4.trans (c4.trans (b4.trans a4)),done,?_⟩
    rw [eq]
    exact reply.2.2.restrict (fun _ h => List.mem_cons_of_mem _ h)
  | ok fields =>
    obtain ⟨n,gap,len,tail⟩ := fields
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,d0,d1,d2,d3,d4⟩ := extraStatus e back (value := 0) reply.1
    rw [if_pos rfl] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (extraStatusScope e)))),fun _ => limit,
      d0.trans (c0.trans (b0.trans a0)),
      d1.trans (c1.trans (b1.trans a1)),
      d2.trans (c2.trans (b2.trans a2)),
      d3.trans (c3.trans (b3.trans a3)),
      d4.trans (c4.trans (b4.trans a4)),done,?_⟩
    rw [eq]
    have data := reply.2
    rw [off] at data
    simpa only [Nat.reduceAdd] using data

end Quic.FrameAck.ARM64
