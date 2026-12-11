import Reference.QuicOnAck

namespace Quic.OnAck.RTTProvenance

structure Row where
  space : Nat
  number : Nat
  timeSent : Nat
  acknowledged : Bool
  knownNonEliciting : Bool
  deriving DecidableEq, Repr

def Row.packet (row : Row) : SentPacket :=
  ⟨{ space := row.space, number := row.number, timeSent := row.timeSent,
     ackEliciting := false, inFlight := false }, 0⟩

def Row.pending (row : Row) : Bool :=
  !row.acknowledged && row.knownNonEliciting

def Row.freshlyCovered (ack : Ack) (row : Row) : Bool :=
  row.pending && ack.covers row.space row.number

def Row.keyInRing (ring : List SentPacket) (row : Row) : Bool :=
  ring.any fun p => p.packet.space == row.space && p.packet.number == row.number

/-- The retained part of the full sent collection. The producer must maintain
unique (space, packet number) keys, coherent live-ring duplicates, and retain
any history-only records required by the claimed reference transition. -/
def retainedSent (ring : List SentPacket) (rows : List Row) : List SentPacket :=
  ring ++ ((rows.filter fun row => row.pending && !row.keyInRing ring).map Row.packet)

def historyCandidate (ack : Ack) (largest : Nat) (rows : List Row) : Option Row :=
  rows.find? fun row => row.freshlyCovered ack && row.number == largest

def retireRow (ack : Ack) (row : Row) : Row :=
  { row with acknowledged := row.acknowledged || ack.covers row.space row.number }

/-- A fresh history candidate is represented exactly once by an existing
coherent ring record or the history-only part of the retained collection.
No history-only record can supply the batch's eliciting evidence. -/
def HistoryProjectionExpected : Prop :=
  (∀ ack largest rows row, historyCandidate ack largest rows = some row →
    row ∈ rows ∧ row.acknowledged = false ∧ row.knownNonEliciting = true ∧
    ack.covers row.space row.number = true ∧ row.number = largest ∧
    (retireRow ack row).acknowledged = true) ∧
  (∀ ring rows (ack : Ack), ((retainedSent ring rows).filter
    (fun p => ack.covers p.packet.space p.packet.number)).any (·.packet.ackEliciting) =
    (ring.filter (fun p => ack.covers p.packet.space p.packet.number)).any (·.packet.ackEliciting)) ∧
  (∀ ring rows ack largest row, historyCandidate ack largest rows = some row →
    row.keyInRing ring = false →
    row.packet ∈ (retainedSent ring rows).filter (fun p => ack.covers p.packet.space p.packet.number))

end Quic.OnAck.RTTProvenance
