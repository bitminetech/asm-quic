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

/-- The builder has no payload and has reserved its initial history slot. -/
structure EmptyBuild where
  app : Bool
  crypto : Bool
  probe : Bool

def EmptyBuild.ready (e : EmptyBuild) : Bool :=
  e.app || e.crypto || e.probe

/-- A known empty build can establish whether the remaining window is used. -/
def expectedEmptyUnderused (prior : Bool) (credit : Credit) (o : Opportunity)
    (e : EmptyBuild) : Bool :=
  if !credit.blocked && o.actionRoom && o.keysAndActive && o.ringRoom then
    if o.window ≤ o.inFlight then false
    else if !e.ready then true
    else if o.window < o.inFlight + maxDatagram then false
    else prior
  else prior

def expectedCommittedUnderused (prior : Bool) (o : Opportunity)
    (inFlight : Nat) : Bool :=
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

def EmptyObservationExpected (candidate : Bool → Credit → Opportunity → EmptyBuild → Bool) :
    Prop :=
  ∀ prior c o e, candidate prior c o e = expectedEmptyUnderused prior c o e

def SuccessfulFillExpected : Prop :=
  ∀ prior o inFlight,
    expectedCommittedUnderused prior o inFlight = false ↔
      prior = false ∨
        (o.inFlight + maxDatagram ≤ o.window ∧ o.window ≤ inFlight)

end Quic.ConnOutput
