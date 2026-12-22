import Expected.QuicTlsHashLinked

namespace Quic.TlsHash.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  sha : List UInt8
  destination : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  count : Guest → Nat
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- The ISA-specific run includes actual fetched steps, a terminating SHA
execution, status zero, digest, frame, register restoration and access bounds. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Limits := ∀ base s, m.entry base s →
  m.count s ≤ 7440 ∧ 728 + m.count s ≤ 8168 ∧ m.budget (m.count s) ≤ 610000

def Relocated :=
  LoadPreserved m.profile ∧ ∀ slide,
    m.destination ((linked m.profile).entry + slide) = (linked m.profile).child + slide

/-- A concrete simultaneous placement for code, digest, transcript and stack.
The caller's x86 return word is at 0x20008. The other stacks end at 0x20000. -/
def Geometry :=
  let l := linked m.profile
  let sp := 0x20000 + m.profile.stack
  m.depth ≤ 600 ∧ 0x10000 + 8168 ≤ sp - m.depth ∧ sp + 8 ≤ l.entry.toNat ∧
    sp + 8 ≤ l.child.toNat ∧ l.child.toNat % 8 = 0 ∧
    (l.entry.toNat + m.wrapper.length ≤ l.child.toNat ∨ l.child.toNat + m.sha.length ≤ l.entry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64 ∧ l.child.toNat + m.sha.length ≤ 2^64 ∧
    l.incoming.length = 5 ∧ l.nested.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 28 else 36)

/-- An empty transcript and every nonempty length with two distinct payloads
fit the same fixed header and writable digest. The bytes outside the payload
can vary independently. -/
def Inputs :=
  ∀ n : Nat, n ≤ 7440 → ∃ a b : List UInt8, a.length = n ∧ b.length = n ∧
    24 + a.length ≤ 7464 ∧ 24 + b.length ≤ 7464 ∧ (0 < n → a ≠ b) ∧ 616 + 32 ≤ 704

def requirements : Requirements := Quic.Put24.Contract.requirements {
  image := m.wrapper
  loading := Relocated m ∧ Geometry m
  status := Total m
  capacity := Limits m ∧ Inputs
  output := Total m
  independence := Total m ∧ Paired m
  rollback := Total m
  commits := Total m
  footprint := Total m ∧ Limits m
  abi := Total m
  execution := Total m ∧ Limits m
  trace := Paired m
  disclosure := Paired m ∧ Total m
  timing := Timing m
  interaction := Relocated m ∧ Total m
}

end Quic.TlsHash.Registered
