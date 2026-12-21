import Proofs.QuicOnAckRound

namespace Quic.OnAck.Registered
open Quic.DetectLoss.Registered (Ring)
open Quic.HeapAlloc (Bytes)

structure ScanFacts (b : Buffers) (q : Request) (rs : List Range) (ring : Ring)
    (rows : List Receipt) (initial : Bytes) : Prop where
  slot : ∀ {i u row}, Retiring b q rs ring rows initial i u → rows[i]? = some row →
    ReadySlot b q rs ring rows.length i row u
  final : ∀ {u}, Retiring b q rs ring rows initial rows.length u →
    RingView b u ring rows.length

theorem remaining {α : Type} {rows todo : List α} {i : Nat} {row : α}
    (h : rows.drop i = row::todo) :
    rows[i]? = some row ∧ rows.drop (i+1) = todo := by
  constructor
  · have eq := congrArg (fun xs => xs[0]?) h
    simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using eq
  · rw [← List.drop_drop,h];rfl

end Quic.OnAck.Registered
