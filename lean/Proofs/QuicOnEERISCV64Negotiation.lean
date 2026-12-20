import Proofs.QuicOnEERISCV64Offer
import Proofs.QuicOnEERISCV64Approve

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire}

def negotiationLog (b : Buffers) (cur : Address) (payload : Wire) (α : Type) :=
  protocolLog b cur (Sum (List AlpnLibp2p.Access) α) ++
  (scratchLog b (cur+4)).map Observation.step ++
  ((checkLog b).map Observation.step ++
    [.nested .alpn (.inr (.inl (alpnLog b payload)))]) ++
  (offerLog b).map Observation.step

theorem negotiate (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (negotiationLog a.b cur payload rest.Log) s t ∧
      LoopAt l a t (if AlpnLibp2p.offersLibp2p payload then 286 else 346)
        (endOf (cur+4) payload) xs q mark := by
  obtain ⟨u,init,after⟩ := protocolExtension e z (protocolChildren a rest) h read
  rw [if_neg (fun ne => ne size)] at after
  obtain ⟨w,copy,staged⟩ := copyALPN e (decodedChildren a (protocolChildren a rest)) after size
  obtain ⟨v,call,returned,result⟩ := checkALPN e image rest staged
  obtain ⟨t,guard,done⟩ := offer e (decodedChildren a (protocolChildren a rest)) returned result
  exact ⟨_,((init.append copy).append call).append guard,done⟩

theorem invalidProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (bad : AlpnLibp2p.offersLibp2p payload = false) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (negotiationLog a.b cur payload rest.Log ++
        (alpnRejectLog a.b).map Observation.step) s t ∧ Rejected a t noALPN := by
  obtain ⟨u,init,after⟩ := negotiate e z image rest h read size
  rw [bad,if_neg (by decide)] at after
  obtain ⟨t,err,reject⟩ := alpnReject e (decodedChildren a (protocolChildren a rest))
    after.scan.exit after.scan.outside
  exact ⟨_,init.append err,reject⟩

def checkedProtocolLog (b : Buffers) (cur : Address) (payload : Wire) (α : Type) :=
  negotiationLog b cur payload α ++ (repeatALPNLog b).map Observation.step

theorem validProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (ok : AlpnLibp2p.offersLibp2p payload = true) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (checkedProtocolLog a.b cur payload rest.Log) s t ∧
      LoopAt l a t (if q.negotiated then 340 else 292)
        (endOf (cur+4) payload) xs q mark := by
  obtain ⟨u,init,after⟩ := negotiate e z image rest h read size
  rw [if_pos ok] at after
  obtain ⟨t,test,done⟩ := repeatALPN e (decodedChildren a (protocolChildren a rest)) after
  exact ⟨_,init.append test,done⟩

theorem repeatProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (ok : AlpnLibp2p.offersLibp2p payload = true) (seen : q.negotiated = true) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (checkedProtocolLog a.b cur payload rest.Log ++
        (decodeRejectLog a.b).map Observation.step) s t ∧ Rejected a t malformed := by
  obtain ⟨u,init,after⟩ := validProtocol e z image rest h read size ok
  rw [if_pos seen] at after
  obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a (protocolChildren a rest))
    after.scan.exit after.scan.outside
  exact ⟨_,init.append err,reject⟩

theorem firstProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (ok : AlpnLibp2p.offersLibp2p payload = true) (fresh : q.negotiated = false) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (checkedProtocolLog a.b cur payload rest.Log ++
        (approveLog a.b).map Observation.step) s t ∧
      LoopAt l a t 96 (endOf (cur+4) payload) xs {q with negotiated := true} mark := by
  obtain ⟨u,init,after⟩ := validProtocol e z image rest h read size ok
  rw [fresh,if_neg (by decide)] at after
  obtain ⟨t,step,done⟩ := approve e (decodedChildren a (protocolChildren a rest)) after fresh
  exact ⟨_,init.append step,done⟩

end Quic.OnEE.RISCV64
