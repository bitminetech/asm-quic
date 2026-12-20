import Proofs.QuicOnEESelection
import Proofs.QuicOnEERISCV64Charge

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

def parseLog (b : Buffers) (α : Type) : Selection → List (Observation (NestedLog α))
  | .short => (shortLog b).map Observation.step
  | .mismatch => mismatchLog b (Sum (List AlpnLibp2p.Access) α)
  | .block path => beginLog b (Sum (List AlpnLibp2p.Access) α) ++
      path.flatMap (events b α)

theorem parseRun (e : Loaded l a) (z : DecoderImage a) (image : ProtocolImage a)
    (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (protocolChildren a rest))
      (parseLog a.b rest.Log (selection a.b.start (incomingWire a.b (bytes a a.initial)))) a.initial t ∧
      scanned l a t (pointer a.b.start (selection a.b.start (incomingWire a.b (bytes a a.initial))))
        (parameters (incomingWire a.b (bytes a a.initial))) := by
  let more := protocolChildren a rest
  cases field : OnEE.word (incomingWire a.b (bytes a a.initial)) with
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

theorem parseCost {α : Type} (b : Buffers) (count : α → Nat) (wire : Wire) :
    cost (charge count) (parseLog b α (selection b.start wire)) ≤ 100 * wire.length + 500 := by
  cases eq : selection b.start wire with
  | short =>
    rw [parseLog,costSteps]
    exact Nat.le_trans (show _ ≤ 100 from Nat.le_of_ble_eq_true rfl) (by omega)
  | mismatch =>
    simp only [parseLog,mismatchLog,checkedLog,blockLog,fieldLog,decodeLog,costAppend,costSteps]
    exact Nat.le_trans (show _ ≤ 100 from Nat.le_of_ble_eq_true rfl) (by omega)
  | block path =>
    have bound := itineraryCost _ _ (visitBound b count) path
    have size := selectionSize eq
    have setup : cost (charge count) (beginLog b (Sum (List AlpnLibp2p.Access) α)) ≤ 100 := by
      simp only [beginLog,checkedLog,blockLog,fieldLog,decodeLog,costAppend,costSteps]
      exact Nat.le_of_ble_eq_true rfl
    rw [parseLog,costAppend]
    exact Nat.le_trans (Nat.add_le_add setup bound) (by omega)

end Quic.OnEE.RISCV64
