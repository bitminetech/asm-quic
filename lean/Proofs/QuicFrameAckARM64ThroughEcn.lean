import Proofs.QuicFrameAckARM64EcnBack
import Proofs.QuicFrameAckRestore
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

structure Publish (a : Invocation os) (x : Packet) (delay prior : Nat)
    (rs : List Range) (wire : Wire) (t : Arm64.State) : Prop where
  active : Active a x.q t 552
  bank : Working os.profile a.b (bytes a.initial.mem) (bytes t.mem) (loopSlots a 0 prior rs.length)
    (rows rs ++ retained x delay)
  cursor : reg t 20 = pointer a.b x wire
  count : reg t 26 = BitVec.ofNat 64 rs.length

def ecnLog (a : Invocation os) (x : Packet) (wire : Wire) (rest : Children Arm64.State) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnTestLog os a.b).map Observation.step ++
    if x.ecn then
      ecnCallLog a (packetIndex x wire) wire rest ++
        ((ecnCheck a.b).map Observation.step ++
          match triple wire with
          | none => []
          | some _ => (ecnBackLog os a.b).map Observation.step)
    else []

theorem throughEcn (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a.initial.mem)) (rest : Children Arm64.State)
    {delay prior : Nat} {rs : List Range} {wire : Wire} {s : Arm64.State}
    (h : Gate a x delay 0 prior rs wire s) :
    ∃ t, Route engine os.profile a.b (decoderChildren a rest) (ecnLog a x wire rest) s t ∧
      (x.ecn = true → (decoderTrace a .ecn (packetIndex x wire) wire).length ≤ 320) ∧
      match (if x.ecn then decodeECN wire else some wire) with
      | none => Short a x t
      | some tail => Publish a x delay prior rs tail t := by
  obtain ⟨u,path,act,same,cur,last,idx⟩ := ecnTest e valid.kind h
  have test := Route.block (c := decoderChildren a rest) path (ecnTestScope e)
  have bank := same.symm ▸ h.bank
  unfold ecnLog
  by_cases ecn : x.ecn = true
  case neg =>
    rw [if_neg ecn] at act
    simp only [if_neg ecn,List.append_nil]
    exact ⟨u,test,fun bad => False.elim (ecn bad),act,bank,cur,idx⟩
  rw [if_pos ecn] at act
  simp only [if_pos ecn,ecn_triple]
  have size : wire.length ≤ x.wire.length := by have := h.ordered.used;omega
  obtain ⟨le,input⟩ := segmentInput e.geometry valid size h.segment
  obtain ⟨v,call,back,stored,decoded,limit,num⟩ :=
    ecnCall e d (x := x) (i := packetIndex x wire) (prior := prior) (index := rs.length)
      act bank cur last idx le input rest
  cases ref : triple wire with
  | none =>
    rw [TripleSite.Decoded,ref] at decoded
    obtain ⟨t,check,err,memEq,_⟩ := checkEcn e back (status := 2) decoded num
    simp only [List.append_nil]
    have small := loopKeep (count := 0) (prior := prior) (index := rs.length) stored
    rw [← memEq] at small
    exact ⟨t,test.append (call.append (.block check (ecnCheckScope e))),fun _ => limit,err,small⟩
  | some vals =>
    obtain ⟨a0,a1,a2,tail⟩ := vals
    rw [TripleSite.Decoded,ref] at decoded
    obtain ⟨_,code,pub⟩ := decoded
    obtain ⟨w,check,ok,memEq,index⟩ := checkEcn e back (status := 0) code num
    rw [← memEq] at stored
    have final : wordAt (bytes w.mem) (cell os.profile a.b 136) =
        BitVec.ofNat 64 (packetIndex x tail) := by
      have loc : (TripleSite.ecn.args os.profile a.b (packetIndex x wire)).slot 3 =
          cell os.profile a.b 136 := by
        change scratchAt os.profile a.b 16 + BitVec.ofNat 64 (8*3) = _
        rw [scratchAt,cell,BitVec.add_assoc]
        cases os <;> rfl
      have step : packetIndex x tail = packetIndex x wire + (wire.length-tail.length) := by
        have := (triple_fields ref).progress
        unfold packetIndex;omega
      rw [memEq,← loc,step]
      exact pub 3 (by simp)
    obtain ⟨t,run,done,unchanged,cursor,number⟩ :=
      ecnBack e ok (stored.bank.value 216 _ (by simp [loopSlots,held])) final index
    rw [← unchanged] at stored
    exact ⟨t,test.append (call.append ((Route.block check (ecnCheckScope e)).append
      (.block run (ecnBackScope e)))),fun _ => limit,done,stored,cursor,number⟩

end Quic.FrameAck.ARM64
