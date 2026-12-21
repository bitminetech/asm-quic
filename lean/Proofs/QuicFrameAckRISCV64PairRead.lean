import Proofs.QuicFrameAckRISCV64Empty
import Proofs.QuicFrameAckRISCV64PairCall
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


def extraReadLog (a : Invocation) (rest : Children RAMMachine) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) :=
  (extraGuardLog a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (extraStageLog a.b cur wire).map Observation.step ++
        ([.step (callEvent a.b .extra),
          .nested .pair (.inr (.inr (.inr (.inl (pairLog a.b wire)))))] ++
         (extraStatusLog a.b).map Observation.step)

theorem extraRead (e : Loaded l a) (d : PairGrant l a) (rest : Children RAMMachine)
    {q : Input} {u0 : RAMMachine} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active l a q u0 266)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last)) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))) (extraReadLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (pairLog a.b wire).length ≤ 288) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) ∧
      match V2.reference wire with
      | .error _ => Active l a q t 340 ∧ Working .linuxRV a.b m (bytes a t) xs ys
      | .ok (n,gap,len,_) => Active l a q t 332 ∧
          Working .linuxRV a.b m (bytes a t)
            ((152,BitVec.ofNat 64 n)::(144,BitVec.ofNat 64 len)::(136,BitVec.ofNat 64 gap)::((160,cur)::xs)) ys := by
  obtain ⟨u,path,ready,same,src,dst,a0,a1,a2,a3,a4⟩ := extraGuard e act cursor stop
  have stage : Working .linuxRV a.b m (bytes a u) xs ys := by rw [same];exact bank
  have run : Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      ((extraGuardLog a.b).map Observation.step) u0 u := .block path (extraGuardScope e)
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
  have off : sharedOffset .linuxRV = 112 := by rfl
  have apart : ∀ j ∈ ((160,cur)::xs).map Prod.fst, sharedOffset .linuxRV + 48 ≤ j ∨ j+8 ≤ sharedOffset .linuxRV+24 := by
    rw [off]
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    all_goals first | decide | have := away j hj;omega
  obtain ⟨w,call,back,reply,c0,c1,c2,c3,c4,limit⟩ :=
    pairCall e d rest (wire := wire) go staged apart stores inp cap result
  unfold PairResult at reply
  cases parsed : V2.reference wire with
  | error _ =>
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,d0,d1,d2,d3,d4⟩ := extraStatus e back (value := 2) reply.2.1
    rw [if_neg (by decide)] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (extraStatusScope e)))),fun _ => limit,
      fun v h => d0 v (c0 v (b0 v (a0 v h))),
      fun v h => d1 v (c1 v (b1 v (a1 v h))),
      fun v h => d2 v (c2 v (b2 v (a2 v h))),
      fun v h => d3 v (c3 v (b3 v (a3 v h))),
      fun v h => d4 v (c4 v (b4 v (a4 v h))),done,?_⟩
    rw [eq]
    exact reply.2.2.restrict (fun _ h => List.mem_cons_of_mem _ h)
  | ok fields =>
    obtain ⟨n,gap,len,tail⟩ := fields
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,d0,d1,d2,d3,d4⟩ := extraStatus e back (value := 0) reply.1
    rw [if_pos rfl] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (extraStatusScope e)))),fun _ => limit,
      fun v h => d0 v (c0 v (b0 v (a0 v h))),
      fun v h => d1 v (c1 v (b1 v (a1 v h))),
      fun v h => d2 v (c2 v (b2 v (a2 v h))),
      fun v h => d3 v (c3 v (b3 v (a3 v h))),
      fun v h => d4 v (c4 v (b4 v (a4 v h))),done,?_⟩
    rw [eq]
    have data := reply.2
    rw [off] at data
    simpa only [Nat.reduceAdd] using data

end Quic.FrameAck.RISCV64
