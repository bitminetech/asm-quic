import Proofs.QuicFrameAckARM64Empty
import Proofs.QuicFrameAckARM64SingleCall
import Proofs.QuicFrameAckARM64FirstSites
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


def firstReadLog (a : Invocation os) (rest : Children Arm64.State) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a rest))).Log) :=
  (firstGuardLog os a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (firstStageLog os a.b cur wire).map Observation.step ++
        ([.step (callEvent a.b .first),
          .nested .single (.inr (.inr (.inl (varintLog os.profile a.b wire))))] ++
         (firstStatusLog os a.b).map Observation.step)

theorem firstRead (e : Loaded l a) (z : SingleGrant a) (rest : Children Arm64.State)
    {q : Input} {u0 : Arm64.State} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 176)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest))) (firstReadLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (varintLog os.profile a.b wire).length ≤ 67) ∧
      reg t 20 = reg u0 20 ∧
      reg t 21 = reg u0 21 ∧
      reg t 24 = reg u0 24 ∧
      match Quic.FrameAck.decode wire with
      | none => Active a q t 280 ∧ Working os.profile a.b m (bytes t.mem) xs ys
      | some (value,tail) => Active a q t 264 ∧
          Working os.profile a.b m (bytes t.mem)
            ((120,BitVec.ofNat 64 value)::(112,BitVec.ofNat 64 (wire.length-tail.length))::((128,cur)::xs)) ys := by
  obtain ⟨u,path,ready,same,src,dst,a0,a1,a2,_⟩ := firstGuard e act cursor stop
  have stage : Working os.profile a.b m (bytes u.mem) xs ys := by rw [same];exact bank
  have run : Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
      ((firstGuardLog os a.b).map Observation.step) u0 u := .block path (firstGuardScope e)
  simp only [seg.done] at ready
  unfold firstReadLog
  by_cases empty : wire.length = 0
  · rw [if_pos empty,List.append_nil]
    rw [if_pos empty] at ready
    have no : Quic.FrameAck.decode wire = none := by rw [List.length_eq_zero_iff.mp empty];rfl
    rw [no]
    exact ⟨u,run,fun h => (h empty).elim,a0,a1,a2,ready,stage⟩
  rw [if_neg empty]
  rw [if_neg empty] at ready
  obtain ⟨v,copy,go,staged,stores,inp,cap,result,b0,b1,b2,_⟩ :=
    firstStage e (decoderChildren a (spaceChildren a (singleChildren a rest))) seg empty ready stage away src dst
  have off : sharedOffset os.profile = 96 := by cases os <;> rfl
  have apart : ∀ j ∈ ((128,cur)::xs).map Prod.fst, sharedOffset os.profile + 32 ≤ j ∨ j+8 ≤ sharedOffset os.profile+16 := by
    rw [off]
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    all_goals first | decide | have := away j hj;omega
  obtain ⟨w,call,back,reply,c0,c1,c2,limit⟩ :=
    singleCall e z rest (wire := wire) go staged apart stores inp cap result
  unfold SingleResult at reply
  cases parsed : Quic.FrameAck.decode wire with
  | none =>
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,d0,d1,d2,_⟩ := firstStatus e back (value := 2) reply.1
    rw [if_neg (by decide)] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (firstStatusScope e)))),fun _ => limit,
      d0.trans (c0.trans (b0.trans a0)),
      d1.trans (c1.trans (b1.trans a1)),
      d2.trans (c2.trans (b2.trans a2)),done,?_⟩
    rw [eq]
    exact reply.2.restrict (fun _ h => List.mem_cons_of_mem _ h)
  | some pair =>
    obtain ⟨value,tail⟩ := pair
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,d0,d1,d2,_⟩ := firstStatus e back (value := 0) reply.1
    rw [if_pos rfl] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (firstStatusScope e)))),fun _ => limit,
      d0.trans (c0.trans (b0.trans a0)),
      d1.trans (c1.trans (b1.trans a1)),
      d2.trans (c2.trans (b2.trans a2)),done,?_⟩
    rw [eq]
    have data := reply.2
    rw [off] at data
    exact data

end Quic.FrameAck.ARM64
