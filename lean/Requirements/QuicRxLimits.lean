import Reference.QuicRxLimits

namespace Quic.RxLimits

/-- Internal slot layout pinned to asm-quic 6f0266b83d7fba29d865064c9f4a9c75c8ad63a7,
    `include/state.inc` and `include/quic.inc`. -/
def streamSize : Nat := 352
def streamSeenOffset : Nat := 320
def streamFinalOffset : Nat := 328
def streamMaxOffset : Nat := 336
def connectionSize : Nat := 2520
def connectionSeenOffset : Nat := 2136
def connectionMaxOffset : Nat := 2128

def requestSize : Nat := 16
def requestEndOffset : Nat := 0
def requestFinalOffset : Nat := 8
def outputSize : Nat := 8

def status : Word := 0

def rejectedStatePreserved : Prop :=
  ∀ s r, (reference s r).decision ≠ .accepted → (reference s r).state = s

def acceptedCredit : Prop :=
  ∀ s r, (reference s r).decision = .accepted →
    let result := (reference s r).state
    result.streamSeen.toNat = max r.endOffset.toNat s.streamSeen.toNat ∧
    result.connectionSeen.toNat =
      s.connectionSeen.toNat + (result.streamSeen.toNat - s.streamSeen.toNat) ∧
    result.streamFinal = (if r.declaresFinal ≠ 0 then r.endOffset else s.streamFinal) ∧
    result.streamMax = s.streamMax ∧ result.connectionMax = s.connectionMax

end Quic.RxLimits
