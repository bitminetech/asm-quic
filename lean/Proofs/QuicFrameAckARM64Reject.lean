import Proofs.QuicFrameAckARM64Walk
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

def Failed (a : Invocation os) (x : Packet) (out : Outcome) (t : Arm64.State) : Prop :=
  restores a t ∧ reg t 0 = 0 ∧
  wordAt (bytes t.mem) a.b.result = cursor x.first out ∧
  wordAt (bytes t.mem) (a.b.result+8) = errorCode out ∧
  (∀ v : Address, a.b.state.Contains v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
  (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat)

def failedShort (os : OS) (b : Buffers) :=
  (truncLog b ++ (resultLog os b ++ restoreLog os.profile b))

def failedRange (os : OS) (b : Buffers) :=
  (malformedLog b ++ (positionLog os b ++ (resultLog os b ++ restoreLog os.profile b)))

variable {x : Packet} {s : Arm64.State}

theorem Short.finish (h : Short a x s) (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((failedShort os a.b).map Observation.step) s t ∧
      Failed a x .truncated t := by
  obtain ⟨t,path,abi,status,out⟩ := truncated e (h.active.result h.bank.saved) c
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,path,abi,status,next,err,?_,?_⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (h.bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (h.bank.fixed v hv)

theorem Rejected.finish {tail : Wire}
    (h : Rejected a x (BitVec.ofNat 64 (packetIndex x tail)) s)
    (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((failedRange os a.b).map Observation.step) s t ∧
      Failed a x (.frameEncoding (x.wire.length - tail.length)) t := by
  obtain ⟨t,path,abi,status,out⟩ := returnMalformed e (h.active.result h.bank.saved) h.cursor c
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,path,abi,status,next,err,?_,?_⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (h.bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (h.bank.fixed v hv)

end Quic.FrameAck.ARM64
