import Proofs.QuicTPWriteReload
import Proofs.QuicTPWriteRoute

namespace Quic.TPWrite.Registered

open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)
open EthLib.Networking.Quic (Varint)

theorem costSteps {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change cost charge (.step e :: es.map Observation.step) = _
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem costInvoke {α : Type} (charge : α → Nat) (log : α) (es : List Event) :
    cost charge (.nested .integer log :: es.map Observation.step) = charge log + es.length := by
  rw [← costSteps charge es]
  simp only [cost,List.map_cons,List.sum_cons]

theorem Served.emitted {p : Profile} {b : Buffers} {m s t : Bytes} {key v : Varint}
    {off : Nat} (h : Served p b m s key v) (g : Geometry p b)
    (d : Quic.TPWrite.Registered.packet b s t off (TPInt.encode key v)) : Quic.TPWrite.Registered.packet b m t off (TPInt.encode key v) := by
  refine ⟨d.1,fun j hj => ?_⟩
  rw [d.2 j hj,h.packet g j hj]

end Quic.TPWrite.Registered
