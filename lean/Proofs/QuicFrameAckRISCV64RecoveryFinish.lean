import Proofs.QuicFrameAckRecoveryPost
import Proofs.QuicFrameAckRISCV64RecoveryBack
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

open Quic.OnAck.Registered (Batch)

def recoveryLog (z : Recovery a) (es : RecoveryTrace) : List (Observation (children z).Log) :=
  (issueLog a.b).map Observation.step ++
    ([.step (callEvent a.b .recover)] ++
      ([recoveryEvent z es] ++
        (successLog a.b ++ (positionLog a.b ++
          (resultLog a.b ++ restoreLog a.b))).map Observation.step))

def RecoveryProof (z : Recovery a) (d : Batch) (loss : DetectLoss.Expected.Input)
    (q : Request) (es : RecoveryTrace) : Prop :=
  (∃ s, Handed .linuxRV a.b z.b (bytes a a.initial) (bytes a s) q d loss ∧
    Quic.OnAck.RISCV64.Shown (z.invokeAt s) d loss es) ∧
  OnAck.Registered.cost Quic.OnAck.RISCV64.charge es ≤ d.budget .linuxRV z.b loss

def Recovered (z : Recovery a) (x : Packet) (d : Batch) (loss : DetectLoss.Expected.Input)
    (q : Request) (t : RAMMachine) : Prop :=
  restores a t ∧ HasWord t 10 (0) ∧
  wordAt (bytes a t) a.b.result = cursor x.first x.result ∧
  wordAt (bytes a t) (a.b.result+8) = errorCode x.result ∧
  DeliveredState .linuxRV a.b z.b (bytes a a.initial) (bytes a t) q d loss ∧
  (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = bytes a a.initial v.toNat)

theorem recover (e : Loaded l a) (z : Recovery a)
    {x : Packet} {d : Batch} {loss : DetectLoss.Expected.Input}
    (valid : x.Valid a.b (bytes a a.initial))
    (owner : Owner .linuxRV a.b z.b x (bytes a a.initial) d loss)
    {delay prior : Nat} {rs : List Range} {wire : Wire} {u : RAMMachine}
    (ack : x.result = .ack (x.wire.length-wire.length) (parsed x delay rs))
    (h : Publish l a x delay prior rs wire u) :
    ∃ es t, Route engine .linuxRV a.b (children z) (recoveryLog z es) u t ∧
      RecoveryProof z d loss (parsed x delay rs) es ∧ Recovered z x d loss (parsed x delay rs) t := by
  have g := e.geometry
  obtain ⟨v,prep,act,bank,ptr,arena,request,array⟩ := issue e h
  let s := callStep l.actualEntry 468 (a.b.child .recovery) v
  obtain ⟨path,start⟩ := launch .recover e act bank z.align
  change Launched a (bytes a a.initial) (ackWords .linuxRV a.b (parsed x delay rs) ++ loopSlots a 0 prior rs.length)
    (rows (parsed x delay rs).ranges.reverse ++ retained x delay) .recover s at start
  have input := handed z.layout g valid owner ack start.bank
  obtain ⟨es,w,call,checked⟩ := recoveryRun e z start
    (arena.callKeep (by decide)) (request.callKeep (by decide)) (array.callKeep (by decide)) input.valid
  obtain ⟨back,cur,fixed⟩ := recoveryBack e z (next := BitVec.ofNat 64 (packetIndex x wire)) start
    (fun _ hv => List.mem_append_right _ (by simp [loopSlots,hv]))
    (ptr.callKeep (by decide)) checked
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

end Quic.FrameAck.RISCV64
