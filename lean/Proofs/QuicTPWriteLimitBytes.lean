import Proofs.QuicTPWriteAppend

namespace Quic.TPWrite.Registered

theorem costAppend {α : Type} (charge : α → Nat) (l r : List (Observation α)) :
    cost charge (l ++ r) = cost charge l + cost charge r := by
  simp only [cost,List.map_append,List.sum_append]

def fields1 (x : Input) := TPInt.encode 1 x.idle
def fields2 (x : Input) := fields1 x ++ TPInt.encode 3 1452
def fields3 (x : Input) := fields2 x ++ TPInt.encode 4 x.maxData
def fields4 (x : Input) := fields3 x ++ TPInt.encode 5 x.streamData
def fields5 (x : Input) := fields4 x ++ TPInt.encode 6 x.streamData
end Quic.TPWrite.Registered
