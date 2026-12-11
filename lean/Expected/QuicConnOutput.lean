import Lean

namespace Quic.ConnOutput

def maxDatagram : Nat := 1200

structure Credit where
  server : Bool
  validated : Bool
  received : Nat
  sent : Nat

/-- RFC 9002 Appendix A.8 applies to unvalidated servers unable to send.
The sender's admission unit is one maximum-size datagram. -/
def Credit.blocked (c : Credit) : Bool :=
  c.server && !c.validated && decide (3 * c.received < c.sent + maxDatagram)

def Credit.charge (c : Credit) (bytes : Nat) : Credit :=
  { c with sent := c.sent + bytes }

structure Opportunity where
  actionRoom : Bool
  keysAndActive : Bool
  ringRoom : Bool
  window : Nat
  inFlight : Nat

/-- Ordinary admission requires a full datagram of window. -/
def Opportunity.ordinary (o : Opportunity) : Bool :=
  decide (o.inFlight + maxDatagram ≤ o.window)

/-- Only a successful empty build establishes that independently admitted
application work is exhausted. A committed send can establish a full window. -/
inductive Observation where
  | unavailable
  | empty
  | committed (inFlight : Nat)

def nextUnderused (prior : Bool) (credit : Credit) (o : Opportunity) :
    Observation → Bool
  | .unavailable => prior
  | .empty =>
      prior || (!credit.blocked && o.actionRoom && o.keysAndActive &&
        o.ringRoom && o.ordinary)
  | .committed inFlight =>
      prior && !(o.ordinary && decide (o.window ≤ inFlight))

/-- An existing time-threshold loss deadline remains the earliest timer
choice here. A blocked server has no probe deadline. -/
def chooseBlockedTimer (loss : Option Nat) : Option Nat := loss

def LastCreditExpected : Prop :=
  ∀ c : Credit, ∀ bytes : Nat,
    c.server = true → c.validated = false → c.blocked = false →
    bytes ≤ maxDatagram →
    3 * c.received < c.sent + bytes + maxDatagram →
    (c.charge bytes).blocked = true ∧ c.sent + bytes ≤ 3 * c.received

def CreditWordComparisonExpected : Prop :=
  ∀ rx tx : BitVec 64,
    let rxWide := 3 * rx.toNat
    let txWide := tx.toNat + maxDatagram
    let radix := 2 ^ 64
    (rxWide / radix < txWide / radix ∨
      rxWide / radix = txWide / radix ∧ rxWide % radix < txWide % radix)
      ↔ rxWide < txWide

def OrdinaryCreditExpected : Prop :=
  ∀ window flight : Nat,
    (flight ≤ window ∧ maxDatagram ≤ window - flight) ↔
      flight + maxDatagram ≤ window

def EmptyObservationExpected : Prop :=
  ∀ prior c o, nextUnderused prior c o .empty = true ↔
    prior = true ∨
      (c.blocked = false ∧ o.actionRoom = true ∧ o.keysAndActive = true ∧
        o.ringRoom = true ∧ o.inFlight + maxDatagram ≤ o.window)

def SuccessfulFillExpected : Prop :=
  ∀ prior c o inFlight,
    nextUnderused prior c o (.committed inFlight) = false ↔
      prior = false ∨
        (o.inFlight + maxDatagram ≤ o.window ∧ o.window ≤ inFlight)

end Quic.ConnOutput
