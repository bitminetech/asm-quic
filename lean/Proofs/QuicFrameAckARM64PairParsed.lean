import Proofs.QuicFrameAckARM64PairRead
import Proofs.QuicFrameAckARM64Advance
import Proofs.QuicFrameAckPop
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


def extraParsedLog (a : Invocation os) (rest : Children Arm64.State) (cur : Address) (wire : Wire) :=
  extraReadLog a rest cur wire ++
    ((match V2.reference wire with
      | .error _ => extraEmptyLog os a.b
      | .ok _ => extraAdvanceLog os a.b) ++ extraPointerLog os a.b).map Observation.step

theorem extraParsed (e : Loaded l a) (d : PairGrant l a) (z : SingleGrant a) (rest : Children Arm64.State)
    {q : Input} {u0 : Arm64.State} {cur last : Address} {m : Bytes} {wire : Wire} {xs ys : Slots}
    (seg : Segment a.b m cur last wire) (act : Active a q u0 324)
    (bank : Working os.profile a.b m (bytes u0.mem) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96)
    (cursor : reg u0 20 = cur) (stop : reg u0 21 = last) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))) (extraParsedLog a rest cur wire) u0 t ∧
      (wire.length ≠ 0 → (pairLog os.profile a.b wire).length ≤ 240) ∧
      match V2.reference wire with
      | .error _ => Active a q t 616 ∧ Working os.profile a.b m (bytes t.mem) xs ys
      | .ok (n,gap,len,tail) =>
          let next := cur + BitVec.ofNat 64 n
          Active a q t 432 ∧ Segment a.b m next last tail ∧
          reg t 0 = next ∧
          Working os.profile a.b m (bytes t.mem)
            ((128,BitVec.ofNat 64 len)::(120,BitVec.ofNat 64 gap)::xs) ys ∧
          reg t 20 = reg u0 20 ∧
          reg t 21 = reg u0 21 ∧
          reg t 24 = reg u0 24 ∧
          reg t 25 = reg u0 25 ∧
          reg t 26 = reg u0 26 := by
  obtain ⟨u,run,limit,a0,a1,a2,a3,a4,result⟩ := extraRead e d z rest seg act bank away cursor stop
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
        (words.bank.value 136 _ (by simp)) (words.bank.value 144 _ (by simp))
    obtain ⟨t,check,done,eq,ptr,_,d0,d1,d2,d3,d4⟩ :=
      extraPointer e after (value := cur + BitVec.ofNat 64 n) (congrArg some addr)
    have fields := Quic.FrameAck.pair parsed
    obtain ⟨nonzero,suffix⟩ := seg.advance (n := n) (by have := fields.positive;omega)
      (by have := fields.size;omega) fields.suffix
    rw [if_neg nonzero] at done
    refine ⟨t,run.append (.block (load.append check)
      ((extraAdvanceScope e).append (extraPointerScope e))),limit,done,suffix,ptr,?_,
      d0.trans (b0.trans a0),
    d1.trans (b1.trans a1),
    d2.trans (b2.trans a2),
    d3.trans (b3.trans a3),
    d4.trans (b4.trans a4)⟩
    rw [eq,same]
    apply words.restrict
    intro w hw
    simp only [List.mem_cons] at hw ⊢
    exact hw.elim (fun e => .inr (.inl e))
      (fun h => .inr (.inr (h.imp_right (fun e => .inr e))))

end Quic.FrameAck.ARM64
