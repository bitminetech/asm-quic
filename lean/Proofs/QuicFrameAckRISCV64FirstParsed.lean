import Proofs.QuicFrameAckRISCV64Advance
import Proofs.QuicFrameAckPop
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


def firstParsedLog (a : Invocation) (rest : Children RAMMachine) (cur : Address) (wire : Wire) :=
  firstReadLog a rest cur wire ++
    ((match Quic.FrameAck.decode wire with
      | none => firstEmptyLog a.b
      | some _ => firstAdvanceLog a.b) ++ firstPointerLog a.b).map Observation.step

theorem firstParsed (e : Loaded l a) (z : SingleGrant a) (rest : Children RAMMachine)
    {q : Input} {u0 : RAMMachine} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active l a q u0 154)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last)) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a rest))) (firstParsedLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (varintLog a.b wire).length ≤ 67) ∧
      Working .linuxRV a.b m (bytes a t) xs ys ∧
      match Quic.FrameAck.decode wire with
      | none => Active l a q t 490
      | some (value,tail) =>
          let next := cur + BitVec.ofNat 64 (wire.length-tail.length)
          Active l a q t 238 ∧ Segment a.b m next last tail ∧
          HasWord t 10 (next) ∧
          HasWord t 11 (BitVec.ofNat 64 value) ∧
          (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
          (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
          (∀ v, HasWord u0 22 v → HasWord t 22 v) := by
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
        (words.bank.value 128 _ (by simp)) (words.bank.value 136 _ (by simp))
        (words.bank.value 144 cur (by simp))
    obtain ⟨t,check,done,eq,ptr,val,d0,d1,d2,_⟩ :=
      firstPointer e after (value := cur + BitVec.ofNat 64 (wire.length-tail.length)) addr
    obtain ⟨nonzero,suffix⟩ := seg.single parsed
    rw [if_neg nonzero] at done
    refine ⟨t,run.append (.block (load.append check)
      ((firstAdvanceScope e).append (firstPointerScope e))),limit,?_,done,suffix,ptr,val _ num,
      fun v h => d0 v (b0 v (a0 v h)),
    fun v h => d1 v (b1 v (a1 v h)),
    fun v h => d2 v (b2 v (a2 v h))⟩
    rw [eq,same]
    apply words.restrict
    intro w hw
    iterate 3 (apply List.mem_cons_of_mem)
    exact hw

end Quic.FrameAck.RISCV64
