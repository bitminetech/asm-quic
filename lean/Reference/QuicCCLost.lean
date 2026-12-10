namespace Quic.CCLost

/-- The state read or written by the loss transition in the portable connection record. -/
structure CongestionState where
  recovery : BitVec 64
  window : BitVec 64
  threshold : BitVec 64
  deriving DecidableEq, Repr

/-- The two-datagram floor for the library's 1200-byte datagrams. -/
def minimumWindow : Nat := 2 * 1200

def newEpoch (state : CongestionState) (sentTime : BitVec 64) : Prop :=
  state.recovery.toNat < sentTime.toNat

instance (state : CongestionState) (sentTime : BitVec 64) : Decidable (newEpoch state sentTime) :=
  inferInstanceAs (Decidable (state.recovery.toNat < sentTime.toNat))

/-- RFC 9002 §7.3.2 and Appendix B.6, immediate state reduction in integer bytes. -/
def transition (state : CongestionState) (sentTime now : BitVec 64) : CongestionState :=
  if newEpoch state sentTime then
    let reduced := state.window.toNat / 2
    ⟨now, BitVec.ofNat 64 (max minimumWindow reduced), BitVec.ofNat 64 reduced⟩
  else state

def status : BitVec 64 := 0

end Quic.CCLost
