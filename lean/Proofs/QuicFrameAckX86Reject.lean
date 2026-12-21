import Proofs.QuicFrameAckX86Walk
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

def Failed (a : Invocation os) (x : Packet) (out : Outcome) (t : Cpu) : Prop :=
  restores a t ∧ t.regs.rax = 0 ∧
  wordAt (bytes t.mem) a.b.result = cursor x.first out ∧
  wordAt (bytes t.mem) (a.b.result+8) = errorCode out ∧
  (∀ v : Address, a.b.state.Contains v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat) ∧
  (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat)

def failedShort (os : OS) (b : Buffers) :=
  (truncLog b ++ (resultLog os b ++ restoreLog os.profile b))

def failedRange (os : OS) (b : Buffers) :=
  (malformedLog b ++ (positionLog os b ++ (resultLog os b ++ restoreLog os.profile b)))

variable {x : Packet} {s : Cpu}

theorem Short.finish (h : Short a x s) (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((failedShort os a.b).map Observation.step) s t ∧
      Failed a x .truncated t := by
  obtain ⟨t,path,abi,status,out⟩ := truncated e (h.active.result h.bank.saved) c
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,path,abi,status,next,err,?_,?_⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (h.bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (h.bank.fixed v hv)

theorem Rejected.finish {tail : Wire}
    (h : Rejected a x (BitVec.ofNat 64 (packetIndex x tail)) s)
    (e : Loaded l a) (c : Children Cpu) :
    ∃ t, Route engine os.profile a.b c ((failedRange os a.b).map Observation.step) s t ∧
      Failed a x (.frameEncoding (x.wire.length - tail.length)) t := by
  obtain ⟨t,path,abi,status,out⟩ := returnMalformed e (h.active.result h.bank.saved) h.cursor c
  obtain ⟨next,err⟩ := finishResult e.geometry out
  refine ⟨t,path,abi,status,next,err,?_,?_⟩
  · exact fun v hv => (finishState e.geometry out v hv).trans (h.bank.arena v hv)
  · exact fun v hv => (finishOutside e.geometry out v (hv _ (by simp))).trans (h.bank.fixed v hv)

end Quic.FrameAck.X86_64
