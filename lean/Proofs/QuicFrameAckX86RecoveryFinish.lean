import Proofs.QuicFrameAckRecoveryPost
import Proofs.QuicFrameAckX86RecoveryBack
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

open Quic.OnAck.Registered (Batch)

def recoveryLog (z : Recovery a) (es : RecoveryTrace) : List (Observation (children z).Log) :=
  (issueLog os a.b).map Observation.step ++
    ([.step (callEvent os.profile a.b .recover)] ++
      ([recoveryEvent z es] ++
        (successLog a.b ++ (positionLog os a.b ++
          (resultLog os a.b ++ restoreLog os.profile a.b))).map Observation.step))

def RecoveryProof (z : Recovery a) (d : Batch) (loss : DetectLoss.Expected.Input)
    (q : Request) (es : RecoveryTrace) : Prop :=
  (∃ s, Handed os.profile a.b z.b (bytes a.initial.mem) (bytes s.mem) q d loss ∧
    Quic.OnAck.X86_64.Shown (z.invokeAt s) d loss es) ∧
  OnAck.Registered.cost Quic.OnAck.X86_64.charge es ≤ d.budget os.profile z.b loss

def Recovered (z : Recovery a) (x : Packet) (d : Batch) (loss : DetectLoss.Expected.Input)
    (q : Request) (t : Cpu) : Prop :=
  restores a t ∧ t.regs.rax = 0 ∧
  wordAt (bytes t.mem) a.b.result = cursor x.first x.result ∧
  wordAt (bytes t.mem) (a.b.result+8) = errorCode x.result ∧
  DeliveredState os.profile a.b z.b (bytes a.initial.mem) (bytes t.mem) q d loss ∧
  (∀ v : Address, untouched os.profile a.b v → bytes t.mem v.toNat = bytes a.initial.mem v.toNat)

theorem recover (e : Loaded l a) (z : Recovery a)
    {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input}
    (valid : x.Valid a.b (bytes a.initial.mem))
    (owner : Owner os.profile a.b z.b x (bytes a.initial.mem) d loss)
    {delay prior : Nat} {rs : List Range} {wire : Wire} {u : Cpu}
    (ack : x.result = .ack (x.wire.length-wire.length) (parsed x delay rs))
    (h : Publish a x delay prior rs wire u) :
    ∃ es t, Route engine os.profile a.b (children z) (recoveryLog z es) u t ∧
      RecoveryProof z d loss (parsed x delay rs) es ∧ Recovered z x d loss (parsed x delay rs) t := by
  have g := e.geometry
  obtain ⟨v,prep,act,bank,ptr,arena,request,array⟩ := issue e h
  let s := invoke a.b .recover v
  obtain ⟨path,start⟩ := launch .recover e act bank z.canon
  change Launched a (bytes a.initial.mem) (ackWords os.profile a.b (parsed x delay rs) ++ loopSlots a 0 prior rs.length)
    (rows (parsed x delay rs).ranges.reverse ++ retained x delay) .recover s at start
  have input := handed z.layout g valid owner ack start.bank
  obtain ⟨es,w,call,checked⟩ := recoveryRun e z start
    arena request array input.valid
  obtain ⟨back,cur,fixed⟩ := recoveryBack e z (next := BitVec.ofNat 64 (packetIndex x wire)) start
    (fun _ hv => List.mem_append_right _ (by simp [loopSlots,hv]))
    ptr act.ambient checked
  obtain ⟨t,last,abi,status,out⟩ := returnSuccess e back cur (children z)
  obtain ⟨next,err⟩ := finishResult g out
  refine ⟨es,t,(Route.block prep (issueScope e)).append
    ((Route.block path (callScope e .recover)).append (call.append last)),
    ⟨⟨s,input,checked.shown⟩,checked.bound⟩,abi,status,?_,?_,?_,?_⟩
  · rw [ack];exact next
  · rw [ack];exact err
  · obtain ⟨final,result,_,_,kept⟩ := checked.effect
    exact recoveryCommit g z.layout z.geometry input result kept out
  · exact fun v hv => (finishOutside g out v (hv _ (by simp))).trans (fixed v hv)

end Quic.FrameAck.X86_64
