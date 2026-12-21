import Proofs.QuicFrameAckARM64Advance
import Proofs.QuicFrameAckPop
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


def firstParsedLog (a : Invocation os) (rest : Children Arm64.State) (cur : Address) (wire : Wire) :=
  firstReadLog a rest cur wire ++
    ((match Quic.FrameAck.decode wire with
      | none => firstEmptyLog os a.b
      | some _ => firstAdvanceLog os a.b) ++ firstPointerLog os a.b).map Observation.step

theorem firstParsed (e : Loaded l a) (z : SingleGrant a) (rest : Children Arm64.State)
    {q : Input} {u0 : Arm64.State} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 176)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a rest))) (firstParsedLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (varintLog os.profile a.b wire).length ≤ 67) ∧
      Working os.profile a.b m (bytes t.mem) xs ys ∧
      match Quic.FrameAck.decode wire with
      | none => Active a q t 616
      | some (value,tail) =>
          let next := cur + BitVec.ofNat 64 (wire.length-tail.length)
          Active a q t 292 ∧ Segment a.b m next last tail ∧
          reg t 0 = next ∧
          reg t 1 = BitVec.ofNat 64 value ∧
          reg t 20 = reg u0 20 ∧
          reg t 21 = reg u0 21 ∧
          reg t 24 = reg u0 24 := by
  obtain ⟨u,run,limit,a0,a1,a2,result⟩ := firstRead e z rest seg act bank away cursor stop
  unfold firstParsedLog
  cases parsed : Quic.FrameAck.decode wire with
  | none =>
    rw [parsed] at result
    obtain ⟨t,finish,done,same⟩ := firstEmpty e result.1 (decoderChildren a (spaceChildren a (singleChildren a rest)))
    exact ⟨t,run.append finish,limit,by rw [same];exact result.2,done⟩
  | some pair =>
    obtain ⟨value,tail⟩ := pair
    rw [parsed] at result
    obtain ⟨go,words⟩ := result
    obtain ⟨v,load,after,same,addr,num,b0,b1,b2,_⟩ :=
      firstAdvance e go (width := BitVec.ofNat 64 (wire.length-tail.length)) (value := BitVec.ofNat 64 value)
        (words.bank.value 112 _ (by simp)) (words.bank.value 120 _ (by simp))
        (words.bank.value 128 cur (by simp))
    obtain ⟨t,check,done,eq,ptr,val,d0,d1,d2,_⟩ :=
      firstPointer e after (value := cur + BitVec.ofNat 64 (wire.length-tail.length)) (congrArg some addr)
    obtain ⟨nonzero,suffix⟩ := seg.single parsed
    rw [if_neg nonzero] at done
    refine ⟨t,run.append (.block (load.append check)
      ((firstAdvanceScope e).append (firstPointerScope e))),limit,?_,done,suffix,ptr,val.trans num,
      d0.trans (b0.trans a0),
    d1.trans (b1.trans a1),
    d2.trans (b2.trans a2)⟩
    rw [eq,same]
    apply words.restrict
    intro w hw
    iterate 3 (apply List.mem_cons_of_mem)
    exact hw

end Quic.FrameAck.ARM64
