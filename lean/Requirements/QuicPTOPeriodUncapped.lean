import Reference.QuicPTOPeriodUncapped

namespace Quic.PTOPeriodUncapped

def connectionSize : Nat := 0x9d8
def delayOffset : Word := 0x830
def smoothOffset : Word := 0x8e0
def varianceOffset : Word := 0x8e8
def countOffset : Word := 0x8f8

abbrev Event := Word × Option (Word × Nat) × Option (Word × Nat)

def extent (p : Word) (n : Nat) : Prop := p.toNat % 8 = 0 ∧ p.toNat + n ≤ 2^64

def apart (a : Word) (an : Nat) (b : Word) (bn : Nat) : Prop :=
  ∀ i, i < an → ∀ j, j < bn → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

structure Arguments where
  conn : Word
  space : Word
  out : Word
  deriving DecidableEq

structure PublicWords where
  space : Word
  smooth : Word
  variance : Word
  delay : Word
  count : Word
  deriving DecidableEq

def readInputs (read : Word → Word) (p : Arguments) : PublicWords :=
  ⟨read p.space, read (p.conn + smoothOffset), read (p.conn + varianceOffset),
    read (p.conn + delayOffset), read (p.conn + countOffset)⟩

def result (w : PublicWords) : Word × Option Word :=
  period w.space w.smooth w.variance w.delay w.count

def permittedAccess (p : Arguments) (e : Event) : Prop :=
  (∀ a, e.2.1 = some a → a.2 = 8 ∧
    (a.1 = p.space ∨ a.1 = p.conn + smoothOffset ∨
      a.1 = p.conn + varianceOffset ∨ a.1 = p.conn + delayOffset ∨
      a.1 = p.conn + countOffset)) ∧
  (∀ a, e.2.2 = some a → a = (p.out, 8))

def basePeriod (variance : Word) : Word :=
  let fourVar := variance <<< (2 : Nat)
  if fourVar.toNat < granularity then 1000 else fourVar

def backoff (count : Word) : Nat := count.toNat

/-- Branch predicates for the checked arithmetic on 64-bit processors. -/
def checkedPeriod (w : PublicWords) : Word × Option Word :=
  if 2 < w.space.toNat ∨ w.variance >>> (62 : Nat) ≠ 0 then (2, none)
  else
    let base := basePeriod w.variance
    let smooth := base + w.smooth
    let delay := if w.space = 2 then w.delay else 0
    let sum := smooth + delay
    let shifted := sum <<< backoff w.count
    if smooth.toNat < base.toNat ∨ sum.toNat < smooth.toNat ∨
      64 ≤ backoff w.count ∨ shifted >>> backoff w.count ≠ sum then (2, none)
    else (0, some shifted)

end Quic.PTOPeriodUncapped
