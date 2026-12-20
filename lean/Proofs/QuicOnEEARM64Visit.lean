import Proofs.QuicOnEEVisits
import Proofs.QuicOnEEARM64Negotiation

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
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def events (p : Profile) (b : Buffers) (α : Type) (item : Address × Visit) :
    List (Observation (NestedLog α)) :=
  let cur := item.1
  let child := Sum (List AlpnLibp2p.Access) α
  match item.2 with
  | .noProtocol => (noProtocolLog p b).map Observation.step
  | .noParameters => (noParametersLog p b).map Observation.step
  | .ready => (finishedLog p b).map Observation.step
  | .broken n => malformedLog p b cur n child
  | .skip => classifyLog p b cur child
  | .parameters => checkedParametersLog p b cur child ++ (markLog b).map Observation.step
  | .repeatedParameters => checkedParametersLog p b cur child ++ (decodeRejectLog p b).map Observation.step
  | .wrongSize => protocolLog p b cur child ++ (alpnRejectLog p b).map Observation.step
  | .invalid v _ => negotiationLog p b cur v α ++ (alpnRejectLog p b).map Observation.step
  | .repeated v _ => checkedProtocolLog p b cur v α ++ (decodeRejectLog p b).map Observation.step
  | .negotiated v _ => checkedProtocolLog p b cur v α ++ (approveLog b).map Observation.step

def advanced (a : Invocation os) (s : Arm64.State) (cur mark : Address) (xs : Wire) : Except Nat Pending → Prop
  | .error code => Rejected a s code
  | .ok q => LoopAt a s 132 cur xs q mark

def scanned (a : Invocation os) (s : Arm64.State) (mark : Address) : Except Nat Wire → Prop
  | .error code => Rejected a s code
  | .ok payload => ScanAt a s 468 ⟨true,some payload⟩ mark

theorem visitRun (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children Arm64.State) (h : LoopAt a s 132 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (events os.profile a.b rest.Log (cur,visit q tag payload)) s t ∧
      advanced a t (endOf (cur+4) payload) (newMark mark (cur,visit q tag payload))
        xs (accept q tag payload) := by
  by_cases alpn : tag = 16
  · subst tag
    by_cases len : payload.length = 9
    · cases offered : AlpnLibp2p.offersLibp2p payload
      · simp only [visit,accept,if_true,dif_pos len,offered,Bool.false_eq_true,if_false,
          Bool.not_false,Bool.or_true]
        exact invalidProtocol e z image rest h read len offered
      · cases seen : q.negotiated
        · simp [visit,accept,len,offered,seen]
          exact firstProtocol e z image rest h read len offered seen
        · simp [visit,accept,len,offered,seen]
          exact repeatProtocol e z image rest h read len offered seen
    · simp [visit,accept,len]
      exact badProtocolSize e z (protocolChildren a rest) h read len
  by_cases params : tag = 57
  · subst tag
    cases hp : q.params with
    | none =>
      simp [visit,accept,hp]
      exact firstParameters e z (protocolChildren a rest) h read hp
    | some data =>
      simp [visit,accept,hp]
      exact repeatParameters e z (protocolChildren a rest) h read (by rw [hp];rfl)
  have old : accept q tag payload = .ok q := by
    unfold accept;split <;> first | contradiction | rfl
  rw [old,visit,if_neg alpn,if_neg params]
  exact ignoredExtension e z (protocolChildren a rest) h read alpn params

theorem closeRun (e : Loaded l a) (rest : Children Arm64.State)
    (h : LoopAt a s 132 cur [] q mark) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (events os.profile a.b rest.Log (cur,closeVisit q)) s t ∧
      scanned a t (newMark mark (cur,closeVisit q)) (finish q) := by
  let c := decodedChildren a (protocolChildren a rest)
  cases seen : q.negotiated
  · simp [finish,closeVisit,seen]
    exact noProtocol e c h seen
  · cases hp : q.params with
    | none =>
      simp [finish,closeVisit,seen,hp]
      exact noParameters e c h seen hp
    | some data =>
      obtain ⟨t,run,atEnd⟩ := finished e c h seen
      rw [hp,if_pos (by rfl)] at atEnd
      have eq : q = ⟨true,some data⟩ := by
        rw [← seen,← hp]
      simp [finish,closeVisit,seen,hp]
      rw [eq] at atEnd
      exact ⟨t,run,atEnd⟩

end Quic.OnEE.ARM64
