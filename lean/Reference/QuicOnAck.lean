import Reference.QuicDetectLoss
import Reference.QuicRTTSample
import Reference.QuicCCAckedRFC
import Reference.QuicCCLost
import Reference.QuicPersistentCongestion

namespace Quic.OnAck

abbrev Word := BitVec 64

structure Range where
  smallest : Nat
  largest : Nat
  deriving DecidableEq, Repr

def Range.contains (r : Range) (pn : Nat) : Bool :=
  decide (r.smallest ≤ pn ∧ pn ≤ r.largest)

structure Ack where
  space : Nat
  ranges : List Range
  delay : Word
  deriving DecidableEq, Repr

def Ack.covers (ack : Ack) (space pn : Nat) : Bool :=
  (ack.space == space) && ack.ranges.any (·.contains pn)

structure SentPacket where
  packet : DetectLoss.Packet
  bytes : Nat
  deriving DecidableEq, Repr

structure State where
  largestAcked : Nat → Option Nat
  sent : List SentPacket
  history : List DetectLoss.HistoryEntry
  bytesInFlight : Nat
  ackElicitingInFlight : Nat → Nat
  lossTime : Nat → Option Nat
  rtt : RTTSample.Estimator
  congestion : CCAcked.CongestionState
  maxAckDelay : Word
  ptoCount : Nat
  isServer : Bool
  handshakeConfirmed : Bool
  windowUnderused : Bool

/-- These effects describe the frame-accounting and timer boundaries. -/
inductive Effect where
  | removeAcked (packet : SentPacket)
  | sampleRTT (latest delay : Word)
  | detectLoss (space : Nat)
  | removeLost (packet : SentPacket)
  | growWindow (packet : SentPacket) (windowUnderused : Bool)
  | resetPTO
  | retime
  deriving DecidableEq, Repr

structure Result where
  state : State
  effects : List Effect

def finiteTime (n : Nat) : Bool :=
  decide (n < DetectLoss.timerNone)

def State.peerCompletedAddressValidation (state : State) : Bool :=
  state.isServer || (state.largestAcked 1).isSome || state.handshakeConfirmed

def State.advanceLargest (state : State) (space largest : Nat) : State :=
  { state with largestAcked := fun candidate =>
      if candidate = space then some (max (state.largestAcked space |>.getD 0) largest)
      else state.largestAcked candidate }

def State.remove (state : State) (entry : SentPacket) : State :=
  let p := entry.packet
  { state with
    sent := state.sent.filter (fun other => !(other.packet.space == p.space &&
      other.packet.number == p.number))
    bytesInFlight := state.bytesInFlight - (if p.inFlight then entry.bytes else 0)
    ackElicitingInFlight := fun space =>
      state.ackElicitingInFlight space - (if p.space == space && p.ackEliciting then 1 else 0) }

def State.updateRTT (state : State) (now : Nat) (ack : Ack) (largest : Nat)
    (newly : List SentPacket) : State × List Effect :=
  if newly.any (·.packet.ackEliciting) then
    match newly.find? (fun p => p.packet.number == largest) with
    | none => (state, [])
    | some p =>
      if finiteTime now && decide (p.packet.timeSent ≤ now) then
        let latest := BitVec.ofNat 64 (now - p.packet.timeSent)
        let delay := if ack.space = 2 then ack.delay else 0
        let rtt := RTTSample.transition state.rtt state.handshakeConfirmed state.maxAckDelay
          latest delay (BitVec.ofNat 64 now)
        ({ state with rtt := rtt }, [.sampleRTT latest delay])
      else (state, [])
  else (state, [])

def State.accountLoss (state : State) (now : Nat) (lost : List DetectLoss.Packet) : State :=
  let previous : CCLost.CongestionState :=
    ⟨state.congestion.recovery, state.congestion.window, state.congestion.threshold⟩
  let reduced := CCLost.transition previous (BitVec.ofNat 64 (DetectLoss.latestInFlightLoss lost))
    (BitVec.ofNat 64 now)
  let first := if state.rtt.first = RTTSample.unset then none else some state.rtt.first.toNat
  let span := DetectLoss.persistentCongestionSpan first state.history lost
  let persistent : PersistentCongestion.RecoveryState :=
    ⟨state.rtt.first, state.rtt.smoothed, state.rtt.variance, state.maxAckDelay, state.rtt.latest,
      state.rtt.minimum, reduced.recovery, reduced.window, reduced.threshold⟩
  let congestion := PersistentCongestion.transition persistent (BitVec.ofNat 64 span)
  { state with
    congestion := ⟨congestion.window, congestion.slowStartThreshold, congestion.recoveryStart⟩
    rtt := { state.rtt with minimum := congestion.minimumRTT } }

def State.growWindow (state : State) (underused : Bool) (entry : SentPacket) : State :=
  let grown := CCAckedRFC.transition state.congestion (BitVec.ofNat 64 entry.packet.timeSent)
    (BitVec.ofNat 64 entry.bytes) (if underused then 1 else 0)
  { state with congestion := grown.state }

def State.finish (state : State) (effects : List Effect) : Result :=
  if state.peerCompletedAddressValidation then
    ⟨{ state with ptoCount := 0 }, effects ++ [.resetPTO, .retime]⟩
  else
    ⟨state, effects ++ [.retime]⟩

/-- RFC 9002 §6.1 and Appendix A.7 in the non-ECN transport profile.
Ranges are the complete validated ACK ranges, ordered from largest downward.
ACK history includes acknowledgements of packets that have already left the
sent-packet collection. The full sent-packet collection includes ACK-only
packets. First Handshake acknowledgement also retimes a client after the
sent-packet collection has lost the acknowledged record. -/
def reference (previous : State) (now : Nat) (ack : Ack) : Result :=
  match ack.ranges.head? with
  | none => ⟨previous, []⟩
  | some first =>
    let state := previous.advanceLargest ack.space first.largest
    let state : State := { state with history := state.history.map fun p =>
      { p with acknowledged := p.acknowledged || ack.covers p.space p.number } }
    let newly := state.sent.filter fun p => ack.covers p.packet.space p.packet.number
    if newly.isEmpty then
      if !previous.peerCompletedAddressValidation && state.peerCompletedAddressValidation then
        ⟨state, [.retime]⟩
      else ⟨state, []⟩
    else
      let state := newly.foldl State.remove state
      let (state, sample) := state.updateRTT now ack first.largest newly
      let detection := DetectLoss.detectAndRemove ack.space now state.rtt.latest.toNat
        state.rtt.smoothed.toNat (state.largestAcked ack.space) (state.sent.map (·.packet))
      let losses := state.sent.filter fun p => detection.lost.contains p.packet
      let state : State := { state with lossTime := fun space =>
        if space = ack.space then detection.lossTime else state.lossTime space }
      let state := (losses.foldl State.remove state).accountLoss now detection.lost
      let growth := newly.filter (·.packet.inFlight)
      let state := growth.foldl (fun s p => s.growWindow previous.windowUnderused p) state
      state.finish ((newly.map Effect.removeAcked) ++ sample ++ [Effect.detectLoss ack.space] ++
        (losses.map Effect.removeLost) ++
        (growth.map fun p => Effect.growWindow p previous.windowUnderused))

end Quic.OnAck
