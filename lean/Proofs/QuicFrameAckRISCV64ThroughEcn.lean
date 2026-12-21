import Proofs.QuicFrameAckRISCV64EcnBack
import Proofs.QuicFrameAckRestore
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

structure Publish (l : Load .linuxRV) (a : Invocation) (x : Packet) (delay prior : Nat)
    (rs : List Range) (wire : Wire) (t : RAMMachine) : Prop where
  active : Active l a x.q t 438
  bank : Working .linuxRV a.b (bytes a a.initial) (bytes a t) (loopSlots a 0 prior rs.length)
    (rows rs ++ retained x delay)
  cursor : HasWord t 18 (pointer a.b x wire)
  count : HasWord t 24 (BitVec.ofNat 64 rs.length)

def ecnLog (a : Invocation) (x : Packet) (wire : Wire) (rest : Children RAMMachine) :
    List (Observation (decoderChildren a rest).Log) :=
  (ecnTestLog a.b).map Observation.step ++
    if x.ecn then
      ecnCallLog a (packetIndex x wire) wire rest ++
        ((ecnCheck a.b).map Observation.step ++
          match triple wire with
          | none => []
          | some _ => (ecnBackLog a.b).map Observation.step)
    else []

theorem throughEcn (e : Loaded l a) (d : DecoderLease a) {x : Packet}
    (valid : x.Valid a.b (bytes a a.initial)) (rest : Children RAMMachine)
    {delay prior : Nat} {rs : List Range} {wire : Wire} {s : RAMMachine}
    (h : Gate l a x delay 0 prior rs wire s) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a rest) (ecnLog a x wire rest) s t ∧
      (x.ecn = true → (decoderTrace a .ecn (packetIndex x wire) wire).length ≤ 320) ∧
      match (if x.ecn then decodeECN wire else some wire) with
      | none => Short l a x t
      | some tail => Publish l a x delay prior rs tail t := by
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
    have final : wordAt (bytes a w) (cell .linuxRV a.b 152) =
        BitVec.ofNat 64 (packetIndex x tail) := by
      have loc : (TripleSite.ecn.args .linuxRV a.b (packetIndex x wire)).slot 3 =
          cell .linuxRV a.b 152 := by
        change scratchAt .linuxRV a.b 16 + BitVec.ofNat 64 (8*3) = _
        rw [scratchAt,cell,BitVec.add_assoc]
        rfl
      have step : packetIndex x tail = packetIndex x wire + (wire.length-tail.length) := by
        have := (triple_fields ref).progress
        unfold packetIndex;omega
      rw [memEq,← loc,step]
      exact pub 3 (by simp)
    obtain ⟨t,run,done,unchanged,cursor,number⟩ :=
      ecnBack e ok (stored.bank.value 232 _ (by simp [loopSlots,held])) final index
    rw [← unchanged] at stored
    exact ⟨t,test.append (call.append ((Route.block check (ecnCheckScope e)).append
      (.block run (ecnBackScope e)))),fun _ => limit,done,stored,cursor,number⟩

end Quic.FrameAck.RISCV64
