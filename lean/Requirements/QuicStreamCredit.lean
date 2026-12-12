import Reference.QuicStreamCredit

namespace Quic.StreamCredit

/-! Layouts pinned to asm-quic 1b39b6cdd23e47beb54268dbc9fc9e075b4e19b8,
`include/state.inc` and `include/quic.inc`. -/
def configSize : Nat := 192
def configConnectionOffset : Nat := 104
def configStreamOffset : Nat := 112

def connectionSize : Nat := 2520
def connectionFlagsOffset : Nat := 72
def connectionMaxOffset : Nat := 2128
def connectionDoneOffset : Nat := 2144

def streamSize : Nat := 352
def streamFlagsOffset : Nat := 48
def streamDoneOffset : Nat := 312
def streamFinalOffset : Nat := 328
def streamMaxOffset : Nat := 336

def status : Word := 0

def validCredit (c : Credit) : Prop :=
  c.consumed.toNat ≤ c.advertised.toNat ∧ c.advertised.toNat ≤ maxOffset

def valid (w : Windows) (s : State) : Prop :=
  w.stream.toNat < 2^60 ∧ w.connection.toNat < 2^60 ∧
  validCredit s.stream ∧ validCredit s.connection

def CreditContract (w : Word) (flag : Word) (before after : Credit) : Prop :=
  after.consumed = before.consumed ∧ validCredit after ∧
  before.advertised.toNat ≤ after.advertised.toNat ∧
  (if after.advertised = before.advertised then after.flags = before.flags
    else after.flags = before.flags ||| flag) ∧
  (after.advertised ≠ before.advertised ↔
    2 * (before.advertised.toNat - before.consumed.toNat) ≤ w.toNat ∧
    before.advertised.toNat < min maxOffset (before.consumed.toNat + w.toNat)) ∧
  (after.advertised ≠ before.advertised →
    after.advertised.toNat = min maxOffset (before.consumed.toNat + w.toNat))

end Quic.StreamCredit
