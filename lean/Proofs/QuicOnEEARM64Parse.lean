import Proofs.QuicOnEESelection
import Proofs.QuicOnEEARM64Charge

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

def parseLog (p : Profile) (b : Buffers) (α : Type) : Selection → List (Observation (NestedLog α))
  | .short => (shortLog p b).map Observation.step
  | .mismatch => mismatchLog p b (Sum (List AlpnLibp2p.Access) α)
  | .block path => beginLog p b (Sum (List AlpnLibp2p.Access) α) ++
      path.flatMap (events p b α)

theorem parseRun (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (protocolChildren a rest))
      (parseLog os.profile a.b rest.Log (selection a.b.start (incomingWire a.b (bytes a.initial.mem)))) a.initial t ∧
      scanned a t (pointer a.b.start (selection a.b.start (incomingWire a.b (bytes a.initial.mem))))
        (parameters (incomingWire a.b (bytes a.initial.mem))) := by
  let more := protocolChildren a rest
  cases field : OnEE.word (incomingWire a.b (bytes a.initial.mem)) with
  | none =>
    have short := wordShort field
    rw [incoming_size] at short
    obtain ⟨t,run,_,_,abi,status,_,mem⟩ := shortRun e (decodedChildren a more) short
    simp only [selection,parameters,field]
    exact ⟨t,run,show Rejected a t malformed from ⟨abi,status,fun v miss _ => mem v miss⟩⟩
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    by_cases valid : n = xs.length
    · subst n
      obtain ⟨u,init,h⟩ := beginScan e z more field
      obtain ⟨t,run,done⟩ := scanRun e z image rest (xs.length / 4) h (Nat.le_refl _)
      simp only [selection,parameters,field,if_true]
      exact ⟨t,init.append run,done⟩
    · obtain ⟨t,run,_,_,abi,status,_,mem⟩ := mismatchRun e z more field valid
      simp only [selection,parameters,field,if_neg valid]
      exact ⟨t,run,show Rejected a t malformed from ⟨abi,status,fun v miss _ => mem v miss⟩⟩

theorem parseCost {α : Type} (p : Profile) (b : Buffers) (count : α → Nat) (wire : Wire) :
    cost (charge count) (parseLog p b α (selection b.start wire)) ≤ 100 * wire.length + 500 := by
  cases eq : selection b.start wire with
  | short =>
    rw [parseLog,costSteps]
    exact Nat.le_trans (show _ ≤ 100 from Nat.le_of_ble_eq_true rfl) (by omega)
  | mismatch =>
    simp only [parseLog,mismatchLog,checkedLog,blockLog,fieldLog,decodeLog,costAppend,costSteps]
    exact Nat.le_trans (show _ ≤ 100 from Nat.le_of_ble_eq_true rfl) (by omega)
  | block path =>
    have bound := itineraryCost _ _ (visitBound p b count) path
    have size := selectionSize eq
    have setup : cost (charge count) (beginLog p b (Sum (List AlpnLibp2p.Access) α)) ≤ 100 := by
      simp only [beginLog,checkedLog,blockLog,fieldLog,decodeLog,costAppend,costSteps]
      exact Nat.le_of_ble_eq_true rfl
    rw [parseLog,costAppend]
    exact Nat.le_trans (Nat.add_le_add setup bound) (by omega)

end Quic.OnEE.ARM64
