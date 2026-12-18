import Proofs.QuicDerTimeSource

namespace Quic.DerTime.Registered

def yearSize (x : Input) : Nat := if x.tag = 23 then 2 else 4

def fitsFormat (x : Input) : Bool :=
  if x.tag = 23 then decide (x.content.length = 13) else
  if x.tag = 24 then decide (x.content.length = 15) else false

theorem fitsFormat_info {x : Input} (h : fitsFormat x) :
    ((x.tag = 23 ∧ yearSize x = 2) ∨ (x.tag = 24 ∧ yearSize x = 4)) ∧
    x.content.length = yearSize x + 11 := by
  unfold fitsFormat at h
  unfold yearSize
  split at h
  next a => simp [a,show x.content.length = 13 by simpa using h]
  next a =>
    split at h
    next b => simp [a,b,show x.content.length = 15 by simpa using h]
    contradiction

theorem reject_format {x : Input} (h : ¬ fitsFormat x) : reference x = reject := by
  rw [parsed_eq]
  unfold fitsFormat at h
  unfold parsed header
  split at h
  next a => simp [a,show x.content.length ≠ 13 by simpa using h]
  next a =>
    split at h
    next b => simp [a,b,show x.content.length ≠ 15 by simpa using h]
    next b => simp [a,b]

theorem reject_suffix {x : Input} (h : x.content.getLast? ≠ some 90) :
    reference x = reject := by
  rw [parsed_eq]
  simp [parsed,header,h]

end Quic.DerTime.Registered
