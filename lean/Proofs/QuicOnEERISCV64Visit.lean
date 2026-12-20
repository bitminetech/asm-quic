import Proofs.QuicOnEEVisits
import Proofs.QuicOnEERISCV64Negotiation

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
variable {q : Pending} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def events (b : Buffers) (α : Type) (item : Address × Visit) :
    List (Observation (NestedLog α)) :=
  let cur := item.1
  let child := Sum (List AlpnLibp2p.Access) α
  match item.2 with
  | .noProtocol => (noProtocolLog b).map Observation.step
  | .noParameters => (noParametersLog b).map Observation.step
  | .ready => (finishedLog b).map Observation.step
  | .broken n => malformedLog b cur n child
  | .skip => classifyLog b cur child
  | .parameters => checkedParametersLog b cur child ++ (markLog b).map Observation.step
  | .repeatedParameters => checkedParametersLog b cur child ++ (decodeRejectLog b).map Observation.step
  | .wrongSize => protocolLog b cur child ++ (alpnRejectLog b).map Observation.step
  | .invalid v _ => negotiationLog b cur v α ++ (alpnRejectLog b).map Observation.step
  | .repeated v _ => checkedProtocolLog b cur v α ++ (decodeRejectLog b).map Observation.step
  | .negotiated v _ => checkedProtocolLog b cur v α ++ (approveLog b).map Observation.step

def advanced (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (cur mark : Address) (xs : Wire) : Except Nat Pending → Prop
  | .error code => Rejected a s code
  | .ok q => LoopAt l a s 96 cur xs q mark

def scanned (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (mark : Address) : Except Nat Wire → Prop
  | .error code => Rejected a s code
  | .ok payload => ScanAt l a s 330 ⟨true,some payload⟩ mark

theorem visitRun (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) (h : LoopAt l a s 96 cur wire q mark)
    (read : extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (events a.b rest.Log (cur,visit q tag payload)) s t ∧
      advanced l a t (endOf (cur+4) payload) (newMark mark (cur,visit q tag payload))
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

theorem closeRun (e : Loaded l a) (rest : Children RAMMachine)
    (h : LoopAt l a s 96 cur [] q mark) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (events a.b rest.Log (cur,closeVisit q)) s t ∧
      scanned l a t (newMark mark (cur,closeVisit q)) (finish q) := by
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

end Quic.OnEE.RISCV64
