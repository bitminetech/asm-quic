import Proofs.QuicFrameAckRangesEnd
import Proofs.QuicFrameAckX86ThroughWidth
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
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

def rangePlan (a : Invocation os) (x : Packet) (rest : Children Cpu) :
    RangePlan (Observation (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest)))).Log) where
  test := (loopGateLog os a.b).map Observation.step
  gap := gapLog a x rest
  width i prior gap len := (widthLog os a.b i prior gap len).map Observation.step
  fits wire := wire.length ≠ 0 → (pairLog os.profile a.b wire).length ≤ 272

def atExit (a : Invocation os) (x : Packet) (delay : Nat) (t : Cpu) :
    RangeExit → Prop
  | .short => Short a x t
  | .invalid tail => Rejected a x (BitVec.ofNat 64 (packetIndex x tail)) t
  | .complete prior rs tail => Gate a x delay 0 prior rs tail t

theorem walk (e : Loaded l a) (d : PairGrant l a) (v : SingleGrant a) (rest : Children Cpu)
    {x : Packet} {delay count prior : Nat} {rs : List Range} {wire : Wire} {s : Cpu}
    (h : Loop a x delay count prior rs wire s) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      ((rangePlan a x rest).log count prior rs.length wire) s t ∧
      (rangePlan a x rest).bounded count prior wire ∧
      atExit a x delay t (rangesEnd count prior rs wire) := by
  induction count generalizing prior rs wire s with
  | zero =>
    obtain ⟨t,path,done⟩ := loopGate e h
    rw [RangePlan.log,RangePlan.bounded,rangesEnd]
    exact ⟨t,.block path (loopGateScope e),trivial,done⟩
  | succ count ih =>
    obtain ⟨u,path,gate⟩ := loopGate e h
    obtain ⟨w,parsed,bound,res⟩ := throughGap e d v rest gate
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

end Quic.FrameAck.X86_64
