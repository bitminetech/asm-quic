namespace Quic.RTTSample

abbrev Word := BitVec 64

structure Estimator where
  latest : Word
  minimum : Word
  smoothed : Word
  variance : Word
  first : Word
  deriving DecidableEq, Repr

def unset : Word := 0xffffffffffffffff

def status : Word := 0

/-- RFC 9002 §§5.2–5.3 and Appendix A.7 with verified erratum 7539.
The estimate uses integer microseconds, rounding each weighted sum down once. -/
def transition (old : Estimator) (confirmed : Bool) (maxDelay latest ackDelay now : Word) :
    Estimator :=
  if old.first = unset then
    ⟨latest, latest, latest, BitVec.ofNat 64 (latest.toNat / 2), now⟩
  else
    let minimum := min old.minimum.toNat latest.toNat
    let delay := if confirmed then min ackDelay.toNat maxDelay.toNat else ackDelay.toNat
    let adjusted := if minimum + delay ≤ latest.toNat then latest.toNat - delay else latest.toNat
    let error := max old.smoothed.toNat adjusted - min old.smoothed.toNat adjusted
    ⟨latest, BitVec.ofNat 64 minimum, BitVec.ofNat 64 ((7 * old.smoothed.toNat + adjusted) / 8),
     BitVec.ofNat 64 ((3 * old.variance.toNat + error) / 4), old.first⟩

end Quic.RTTSample
