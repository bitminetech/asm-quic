import Proofs.Baseline
import Reference.QuicCCAcked

namespace Quic.CCAcked

def stateSize : Nat := 24

def windowOffset : Word := 0
def thresholdOffset : Word := 8
def recoveryOffset : Word := 16

def AlignedExtent (base : Word) (size : Nat) : Prop :=
  base.toNat % 8 = 0 ∧ (Quic.Baseline.Region.mk base size).Valid

def Apart (a : Word) (an : Nat) (b : Word) (bn : Nat) : Prop :=
  ∀ i, i < an → ∀ j, j < bn → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

def snapshot (readWord : Word → Word) (cc : Word) : CongestionState :=
  ⟨readWord (cc + windowOffset), readWord (cc + thresholdOffset),
   readWord (cc + recoveryOffset)⟩

abbrev TraceEvent := Word × Option (Word × Nat) × Option (Word × Nat)

def relativeAddress (base : Word) (offset : Nat) : Word :=
  base + BitVec.ofNat 64 offset

end Quic.CCAcked

namespace Quic.CCAcked

def updatesWindow (s : CongestionState) (sent size : Word) : Bool :=
  decide (s.recovery.toNat < sent.toNat) && (transition s sent size).status == 0

/-- Per-target fetch sites in a public restoring-division loop. -/
def divisionSites (common subtract loop : List Nat) (d : Word) :
    Nat → Word → List Nat
  | 0, _ => []
  | k + 1, r =>
    if d.toNat ≤ (r >>> k).toNat then
      common ++ subtract ++ loop ++ divisionSites common subtract loop d k (r - (d <<< k))
    else
      common ++ loop ++ divisionSites common subtract loop d k r

def outsideRecovery (s : CongestionState) (sent : Word) : Prop := s.recovery.toNat < sent.toNat
instance (s : CongestionState) (sent : Word) : Decidable (outsideRecovery s sent) :=
  inferInstanceAs (Decidable (s.recovery.toNat < sent.toNat))

def avoidance (s : CongestionState) : Prop := s.threshold.toNat ≤ s.window.toNat
instance (s : CongestionState) : Decidable (avoidance s) :=
  inferInstanceAs (Decidable (s.threshold.toNat ≤ s.window.toNat))

end Quic.CCAcked
