import Proofs.QuicFrameAckRangesEnd
import Proofs.QuicFrameAckRISCV64ThroughWidth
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

def rangePlan (a : Invocation) (x : Packet) (rest : Children RAMMachine) :
    RangePlan (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) where
  test := (loopGateLog a.b).map Observation.step
  gap := gapLog a x rest
  width i prior gap len := (widthLog a.b i prior gap len).map Observation.step
  fits wire := wire.length ≠ 0 → (pairLog a.b wire).length ≤ 288

def atExit (l : Load .linuxRV) (a : Invocation) (x : Packet) (delay : Nat) (t : RAMMachine) :
    RangeExit → Prop
  | .short => Short l a x t
  | .invalid tail => Rejected l a x (BitVec.ofNat 64 (packetIndex x tail)) t
  | .complete prior rs tail => Gate l a x delay 0 prior rs tail t

theorem walk (e : Loaded l a) (d : PairGrant l a) (rest : Children RAMMachine)
    {x : Packet} {delay count prior : Nat} {rs : List Range} {wire : Wire} {s : RAMMachine}
    (h : Loop l a x delay count prior rs wire s) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      ((rangePlan a x rest).log count prior rs.length wire) s t ∧
      (rangePlan a x rest).bounded count prior wire ∧
      atExit l a x delay t (rangesEnd count prior rs wire) := by
  induction count generalizing prior rs wire s with
  | zero =>
    obtain ⟨t,path,done⟩ := loopGate e h
    rw [RangePlan.log,RangePlan.bounded,rangesEnd]
    exact ⟨t,.block path (loopGateScope e),trivial,done⟩
  | succ count ih =>
    obtain ⟨u,path,gate⟩ := loopGate e h
    obtain ⟨w,parsed,bound,res⟩ := throughGap e d rest gate
    have test := Route.block (c := (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))) path (loopGateScope e)
    rw [RangePlan.log,RangePlan.bounded,rangesEnd]
    cases ref : V2.reference wire with
    | error code =>
      rw [ref] at res
      simp only [List.append_nil]
      exact ⟨w,test.append parsed,⟨bound,trivial⟩,res⟩
    | ok fields =>
      obtain ⟨n,gap,len,tail⟩ := fields
      rw [ref] at res
      obtain ⟨z,checked,next⟩ := throughWidth e gate res (Quic.FrameAck.pair ref) (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      by_cases enough : gap+2+len ≤ prior
      · rw [if_pos enough] at next
        obtain ⟨t,run,small,done⟩ := ih next
        simp only [if_pos enough]
        exact ⟨t,test.append (parsed.append (checked.append run)),⟨bound,small⟩,done⟩
      · rw [if_neg enough] at next
        simp only [if_neg enough,List.append_nil]
        exact ⟨z,test.append (parsed.append checked),⟨bound,trivial⟩,next⟩

end Quic.FrameAck.RISCV64
