import Proofs.QuicTPReadReply
import Expected.QuicTPReadVarint

namespace Quic.TPRead.Registered
open Quic.HeapFree.Registered (Event)

def decoderCharge {α : Type} (rest : α → Nat) :
    Sum (List Vget.TraceEvent) α → Nat
  | .inl trace => trace.length
  | .inr log => rest log

theorem costAppend {α : Type} (charge : α → Nat) (l r : List (Observation α)) :
    cost charge (l ++ r) = cost charge l + cost charge r := by
  simp only [cost,List.map_append,List.sum_append]

theorem costSteps {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem costDecoder {α : Type} (rest : α → Nat) (es : List Event) (vs : List Vget.TraceEvent) :
    cost (decoderCharge rest) (es.map Observation.step ++ [.nested .varint (.inl vs)]) =
      es.length + vs.length := by
  rw [costAppend,costSteps]
  simp [cost,decoderCharge]

end Quic.TPRead.Registered
