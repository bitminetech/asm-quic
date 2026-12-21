import Proofs.QuicFrameAckRISCV64Empty
import Proofs.QuicFrameAckRISCV64SingleCall
import Proofs.QuicFrameAckRISCV64FirstSites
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


def firstReadLog (a : Invocation) (rest : Children RAMMachine) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a rest))).Log) :=
  (firstGuardLog a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (firstStageLog a.b cur wire).map Observation.step ++
        ([.step (callEvent a.b .first),
          .nested .single (.inr (.inr (.inl (varintLog a.b wire))))] ++
         (firstStatusLog a.b).map Observation.step)

theorem firstRead (e : Loaded l a) (z : SingleGrant a) (rest : Children RAMMachine)
    {q : Input} {u0 : RAMMachine} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active l a q u0 154)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last)) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest))) (firstReadLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (varintLog a.b wire).length ≤ 67) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      match Quic.FrameAck.decode wire with
      | none => Active l a q t 230 ∧ Working .linuxRV a.b m (bytes a t) xs ys
      | some (value,tail) => Active l a q t 220 ∧
          Working .linuxRV a.b m (bytes a t)
            ((136,BitVec.ofNat 64 value)::(128,BitVec.ofNat 64 (wire.length-tail.length))::((144,cur)::xs)) ys := by
  obtain ⟨u,path,ready,same,src,dst,a0,a1,a2,_⟩ := firstGuard e act cursor stop
  have stage : Working .linuxRV a.b m (bytes a u) xs ys := by rw [same];exact bank
  have run : Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest)))
      ((firstGuardLog a.b).map Observation.step) u0 u := .block path (firstGuardScope e)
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
  have off : sharedOffset .linuxRV = 112 := by rfl
  have apart : ∀ j ∈ ((144,cur)::xs).map Prod.fst, sharedOffset .linuxRV + 32 ≤ j ∨ j+8 ≤ sharedOffset .linuxRV+16 := by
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
      fun v h => d0 v (c0 v (b0 v (a0 v h))),
      fun v h => d1 v (c1 v (b1 v (a1 v h))),
      fun v h => d2 v (c2 v (b2 v (a2 v h))),done,?_⟩
    rw [eq]
    exact reply.2.restrict (fun _ h => List.mem_cons_of_mem _ h)
  | some pair =>
    obtain ⟨value,tail⟩ := pair
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,d0,d1,d2,_⟩ := firstStatus e back (value := 0) reply.1
    rw [if_pos rfl] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (firstStatusScope e)))),fun _ => limit,
      fun v h => d0 v (c0 v (b0 v (a0 v h))),
      fun v h => d1 v (c1 v (b1 v (a1 v h))),
      fun v h => d2 v (c2 v (b2 v (a2 v h))),done,?_⟩
    rw [eq]
    have data := reply.2
    rw [off] at data
    exact data

end Quic.FrameAck.RISCV64
