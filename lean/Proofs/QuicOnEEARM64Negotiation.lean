import Proofs.QuicOnEEARM64Offer
import Proofs.QuicOnEEARM64Approve

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire}

def negotiationLog (p : Profile) (b : Buffers) (cur : Address) (payload : Wire) (α : Type) :=
  protocolLog p b cur (Sum (List AlpnLibp2p.Access) α) ++
  (scratchLog p b (cur+4)).map Observation.step ++
  ((checkLog b).map Observation.step ++
    [.nested .alpn (.inr (.inl (alpnLog p b payload)))]) ++
  (offerLog p b).map Observation.step

theorem negotiate (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children Arm64.State) (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (negotiationLog os.profile a.b cur payload rest.Log) s t ∧
      LoopAt a t (if AlpnLibp2p.offersLibp2p payload then 420 else 492)
        (endOf (cur+4) payload) xs q mark := by
  obtain ⟨u,init,after⟩ := protocolExtension e z (protocolChildren a rest) h read
  rw [if_neg (fun ne => ne size)] at after
  obtain ⟨w,copy,staged⟩ := copyALPN e (decodedChildren a (protocolChildren a rest)) after size
  obtain ⟨v,call,returned,result⟩ := checkALPN e image rest staged
  obtain ⟨t,guard,done⟩ := offer e (decodedChildren a (protocolChildren a rest)) returned result
  exact ⟨_,((init.append copy).append call).append guard,done⟩

theorem invalidProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children Arm64.State) (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (bad : AlpnLibp2p.offersLibp2p payload = false) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (negotiationLog os.profile a.b cur payload rest.Log ++
        (alpnRejectLog os.profile a.b).map Observation.step) s t ∧ Rejected a t noALPN := by
  obtain ⟨u,init,after⟩ := negotiate e z image rest h read size
  rw [bad,if_neg (by decide)] at after
  obtain ⟨t,err,reject⟩ := alpnReject e (decodedChildren a (protocolChildren a rest))
    after.scan.exit after.scan.outside
  exact ⟨_,init.append err,reject⟩

def checkedProtocolLog (p : Profile) (b : Buffers) (cur : Address) (payload : Wire) (α : Type) :=
  negotiationLog p b cur payload α ++ (repeatALPNLog b).map Observation.step

theorem validProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children Arm64.State) (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (ok : AlpnLibp2p.offersLibp2p payload = true) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (checkedProtocolLog os.profile a.b cur payload rest.Log) s t ∧
      LoopAt a t (if q.negotiated then 484 else 424)
        (endOf (cur+4) payload) xs q mark := by
  obtain ⟨u,init,after⟩ := negotiate e z image rest h read size
  rw [if_pos ok] at after
  obtain ⟨t,test,done⟩ := repeatALPN e (decodedChildren a (protocolChildren a rest)) after
  exact ⟨_,init.append test,done⟩

theorem repeatProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children Arm64.State) (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (ok : AlpnLibp2p.offersLibp2p payload = true) (seen : q.negotiated = true) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (checkedProtocolLog os.profile a.b cur payload rest.Log ++
        (decodeRejectLog os.profile a.b).map Observation.step) s t ∧ Rejected a t malformed := by
  obtain ⟨u,init,after⟩ := validProtocol e z image rest h read size ok
  rw [if_pos seen] at after
  obtain ⟨t,err,reject⟩ := decodeReject e (decodedChildren a (protocolChildren a rest))
    after.scan.exit after.scan.outside
  exact ⟨_,init.append err,reject⟩

theorem firstProtocol (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children Arm64.State) (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (16,payload,xs)) (size : payload.length = 9)
    (ok : AlpnLibp2p.offersLibp2p payload = true) (fresh : q.negotiated = false) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (checkedProtocolLog os.profile a.b cur payload rest.Log ++
        (approveLog a.b).map Observation.step) s t ∧
      LoopAt a t 132 (endOf (cur+4) payload) xs {q with negotiated := true} mark := by
  obtain ⟨u,init,after⟩ := validProtocol e z image rest h read size ok
  rw [fresh,if_neg (by decide)] at after
  obtain ⟨t,step,done⟩ := approve e (decodedChildren a (protocolChildren a rest)) after fresh
  exact ⟨_,init.append step,done⟩

end Quic.OnEE.ARM64
