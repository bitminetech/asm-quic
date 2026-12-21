import Proofs.QuicFrameAckX86Empty
import Proofs.QuicFrameAckX86SingleCall
import Proofs.QuicFrameAckX86FirstSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)


def firstReadLog (a : Invocation os) (rest : Children Cpu) (cur : Address) (wire : Wire) :
    List (Observation (decoderChildren a (spaceChildren a (singleChildren a rest))).Log) :=
  (firstGuardLog os a.b).map Observation.step ++
    if wire.length = 0 then [] else
      (firstStageLog os a.b cur wire).map Observation.step ++
        ([.step (callEvent os.profile a.b .first),
          .nested .single (.inr (.inr (.inl (varintLog os.profile a.b wire))))] ++
         (firstStatusLog os a.b).map Observation.step)

theorem firstRead (e : Loaded l a) (z : SingleGrant a) (rest : Children Cpu)
    {q : Input} {u0 : Cpu} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 216)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 88 ≤ j ∨ j+8 ≤ 32)
    (cursor : u0.regs.rbp = cur) (stop : u0.regs.r12 = last) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest))) (firstReadLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (varintLog os.profile a.b wire).length ≤ 67) ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 ∧
      match Quic.FrameAck.decode wire with
      | none => Active a q t 330 ∧ Working os.profile a.b m (bytes t.mem) xs ys
      | some (value,tail) => Active a q t 315 ∧
          t.regs.rdi = cur ∧
          Working os.profile a.b m (bytes t.mem)
            ((56,BitVec.ofNat 64 value)::(48,BitVec.ofNat 64 (wire.length-tail.length))::((72,last)::(64,cur)::xs)) ys := by
  obtain ⟨u,path,ready,same,src,dst,a0,a1⟩ := firstGuard e act cursor stop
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
    exact ⟨u,run,fun h => (h empty).elim,a0,a1,ready,stage⟩
  rw [if_neg empty]
  rw [if_neg empty] at ready
  obtain ⟨v,copy,go,staged,stores,inp,cap,result,b0,b1⟩ :=
    firstStage e (decoderChildren a (spaceChildren a (singleChildren a rest))) seg empty ready stage away src dst
  have off : sharedOffset os.profile = 32 := by cases os <;> rfl
  have apart : ∀ j ∈ ((72,last)::(64,cur)::xs).map Prod.fst, sharedOffset os.profile + 32 ≤ j ∨ j+8 ≤ sharedOffset os.profile+16 := by
    rw [off]
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    all_goals first | decide | have := away j hj;omega
  obtain ⟨w,call,back,reply,c0,c1,limit⟩ :=
    singleCall e z rest (wire := wire) go staged apart stores inp cap result
  unfold SingleResult at reply
  cases parsed : Quic.FrameAck.decode wire with
  | none =>
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,_,d0,d1⟩ := firstStatus e back (value := 2) reply.1
    rw [if_neg (by decide)] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (firstStatusScope e)))),fun _ => limit,
      d0.trans (c0.trans (b0.trans a0)),
      d1.trans (c1.trans (b1.trans a1)),done,?_⟩
    rw [eq]
    exact reply.2.restrict (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  | some pair =>
    obtain ⟨value,tail⟩ := pair
    rw [parsed] at reply
    obtain ⟨t,check,done,eq,input,d0,d1⟩ := firstStatus e back (value := 0) reply.1
    rw [if_pos rfl] at done
    refine ⟨t,run.append (copy.append (call.append (.block check (firstStatusScope e)))),fun _ => limit,
      d0.trans (c0.trans (b0.trans a0)),
      d1.trans (c1.trans (b1.trans a1)),done,?_,?_⟩
    · exact input.trans (reply.2.bank.value 64 cur (by simp))
    rw [eq]
    have data := reply.2
    rw [off] at data
    exact data

end Quic.FrameAck.X86_64
