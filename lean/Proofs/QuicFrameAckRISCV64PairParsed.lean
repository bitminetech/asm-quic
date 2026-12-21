import Proofs.QuicFrameAckRISCV64PairRead
import Proofs.QuicFrameAckRISCV64Advance
import Proofs.QuicFrameAckPop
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


def extraParsedLog (a : Invocation) (rest : Children RAMMachine) (cur : Address) (wire : Wire) :=
  extraReadLog a rest cur wire ++
    ((match V2.reference wire with
      | .error _ => extraEmptyLog a.b
      | .ok _ => extraAdvanceLog a.b) ++ extraPointerLog a.b).map Observation.step

theorem extraParsed (e : Loaded l a) (d : PairGrant l a) (rest : Children RAMMachine)
    {q : Input} {u0 : RAMMachine} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active l a q u0 266)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last)) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))) (extraParsedLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (pairLog a.b wire).length ≤ 288) ∧
      match V2.reference wire with
      | .error _ => Active l a q t 490 ∧ Working .linuxRV a.b m (bytes a t) xs ys
      | .ok (n,gap,len,tail) =>
          let next := cur + BitVec.ofNat 64 n
          Active l a q t 344 ∧ Segment a.b m next last tail ∧
          HasWord t 10 (next) ∧
          Working .linuxRV a.b m (bytes a t)
            ((144,BitVec.ofNat 64 len)::(136,BitVec.ofNat 64 gap)::xs) ys ∧
          (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
          (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
          (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
          (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
          (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  obtain ⟨u,run,limit,a0,a1,a2,a3,a4,result⟩ := extraRead e d rest seg act bank away cursor stop
  unfold extraParsedLog
  cases parsed : V2.reference wire with
  | error _ =>
    rw [parsed] at result
    obtain ⟨t,finish,done,same⟩ := extraEmpty e result.1 (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
    exact ⟨t,run.append finish,limit,done,by rw [same];exact result.2⟩
  | ok fields =>
    obtain ⟨n,gap,len,tail⟩ := fields
    rw [parsed] at result
    obtain ⟨go,words⟩ := result
    obtain ⟨v,load,after,same,addr,b0,b1,b2,b3,b4⟩ :=
      extraAdvance e go (cur := cur) (width := BitVec.ofNat 64 n)
        (words.bank.value 152 _ (by simp)) (words.bank.value 160 _ (by simp))
    obtain ⟨t,check,done,eq,ptr,_,d0,d1,d2,d3,d4⟩ :=
      extraPointer e after (value := cur + BitVec.ofNat 64 n) addr
    have fields := Quic.FrameAck.pair parsed
    obtain ⟨nonzero,suffix⟩ := seg.advance (n := n) (by have := fields.positive;omega)
      (by have := fields.size;omega) fields.suffix
    rw [if_neg nonzero] at done
    refine ⟨t,run.append (.block (load.append check)
      ((extraAdvanceScope e).append (extraPointerScope e))),limit,done,suffix,ptr,?_,
      fun v h => d0 v (b0 v (a0 v h)),
    fun v h => d1 v (b1 v (a1 v h)),
    fun v h => d2 v (b2 v (a2 v h)),
    fun v h => d3 v (b3 v (a3 v h)),
    fun v h => d4 v (b4 v (a4 v h))⟩
    rw [eq,same]
    apply words.restrict
    intro w hw
    simp only [List.mem_cons] at hw ⊢
    exact hw.elim (fun e => .inr (.inl e))
      (fun h => .inr (.inr (h.imp_right (fun e => .inr e))))

end Quic.FrameAck.RISCV64
