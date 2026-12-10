namespace Quic.CCAcked

abbrev Word := BitVec 64

structure CongestionState where
  window : Word
  threshold : Word
  recovery : Word
  deriving DecidableEq, Repr

structure Result where
  status : Word
  state : CongestionState
  deriving DecidableEq, Repr

def datagramSize : Nat := 1200

def limit : Nat := 2 ^ 64

def invalidArgument : Word := 2

/-- RFC 9002 §§7.3.1 and 7.3.3, Appendix B.5, rounded down to whole bytes.
The implementation's machine range is checked before publishing the window. -/
def transition (state : CongestionState) (sentTime size : Word) : Result :=
  if sentTime.toNat ≤ state.recovery.toNat then
    ⟨0, state⟩
  else
    let avoidance := state.threshold.toNat ≤ state.window.toNat
    let numerator := datagramSize * size.toNat
    if avoidance ∧ (state.window = 0 ∨ limit ≤ numerator) then
      ⟨invalidArgument, state⟩
    else
      let growth := if avoidance then numerator / state.window.toNat else size.toNat
      let newWindow := state.window.toNat + growth
      if newWindow < limit then
        ⟨0, { state with window := BitVec.ofNat 64 newWindow }⟩
      else
        ⟨invalidArgument, state⟩

end Quic.CCAcked
