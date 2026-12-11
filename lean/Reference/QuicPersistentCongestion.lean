namespace Quic.PersistentCongestion

abbrev Word := BitVec 64

inductive Space where | initial | handshake | application
  deriving DecidableEq, Repr

/-- The bounded connection-wide packet history at the loss-batch boundary.
Packet identity remains space-qualified even when packet numbers or send times coincide. -/
structure Packet where
  space : Space
  number : Word
  sent : Word
  eliciting : Bool
  acknowledged : Bool
  lostInBatch : Bool
  deriving DecidableEq, Repr

structure RecoveryState where
  firstRTT : Word
  smoothedRTT : Word
  variance : Word
  maxAckDelay : Word
  latestRTT : Word
  minimumRTT : Word
  recoveryStart : Word
  window : Word
  slowStartThreshold : Word
  deriving DecidableEq, Repr

def noSample : Word := 18446744073709551615
def minimumWindow : Word := 2400

/-- RFC 9002 §7.6.1, with no PTO backoff or packet-number-space adjustment. -/
def RecoveryState.duration (state : RecoveryState) : Nat :=
  3 * (state.smoothedRTT.toNat + max (4 * state.variance.toNat) 1000 + state.maxAckDelay.toNat)

def eligible (first : Word) (packet : Packet) : Bool :=
  decide (first.toNat < packet.sent.toNat) && packet.eliciting && packet.lostInBatch

def interrupts (a b seen : Packet) : Bool :=
  seen.acknowledged && decide (a.sent.toNat < seen.sent.toNat ∧ seen.sent.toNat < b.sent.toNat)

def interval (first : Word) (history : List Packet) (a b : Packet) : Bool :=
  eligible first a && eligible first b && !history.any (interrupts a b)

/-- Producer summary. A missing, zero-length or reversed interval contributes zero. -/
def maximumSpan (first : Word) (history : List Packet) : Nat :=
  (history.flatMap fun a => history.filterMap fun b =>
    if interval first history a b then some (b.sent.toNat - a.sent.toNat) else none).foldr max 0

/-- RFC 9002 §7.6.2 as a predicate over the history, independent of the summary. -/
def RecoveryState.establishes (state : RecoveryState) (history : List Packet) : Prop :=
  ∃ a ∈ history, ∃ b ∈ history,
    a.lostInBatch = true ∧ b.lostInBatch = true ∧
    a.eliciting = true ∧ b.eliciting = true ∧
    state.firstRTT.toNat < a.sent.toNat ∧ state.firstRTT.toNat < b.sent.toNat ∧
    state.duration + a.sent.toNat < b.sent.toNat ∧
    ∀ seen ∈ history, seen.acknowledged = true →
      ¬(a.sent.toNat < seen.sent.toNat ∧ seen.sent.toNat < b.sent.toNat)

def RecoveryState.collapse (state : RecoveryState) : RecoveryState :=
  { state with window := minimumWindow, recoveryStart := 0, minimumRTT := state.latestRTT }

/-- Appendix B.8 and §5.2. All other state fields keep their original values. -/
def transition (state : RecoveryState) (span : Word) : RecoveryState :=
  if state.duration < span.toNat then state.collapse else state

def status : Word := 0

end Quic.PersistentCongestion
