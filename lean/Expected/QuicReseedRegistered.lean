import Expected.QuicReseedMemory

namespace Quic.Reseed.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  sha : List UInt8
  destination : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- The ISA-specific run includes actual fetched steps, a terminating SHA
execution, the key update, frame preservation and register restoration. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Limits := m.depth ≤ 696 ∧ m.budget ≤ 10500

def child (p : Profile) := (Quic.TlsHash.Registered.linked p).child

def Relocated :=
  LoadPreserved m.profile ∧ ∀ slide,
    m.destination ((linkMap m.profile).entry + slide) = child m.profile + slide

/-- Place the node at 0x10000, entropy at 0x11000, and the private stack
below 0x20000 plus the ABI adjustment. Check both image extents together. -/
def Geometry :=
  let l := linkMap m.profile
  let sha := child m.profile
  let sp := 0x20000 + m.profile.stack
  0x10000 + 224 + 32 ≤ 0x11000 ∧ 0x11000 + 32 ≤ sp - m.depth ∧
    sp + 8 ≤ l.entry.toNat ∧ sp + 8 ≤ sha.toNat ∧ sha.toNat % 8 = 0 ∧
    (l.entry.toNat + m.wrapper.length ≤ sha.toNat ∨ sha.toNat + m.sha.length ≤ l.entry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64 ∧ sha.toNat + m.sha.length ≤ 2^64 ∧
    l.nested.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 139 else if m.profile = .linuxRV then 98 else 96) ∧
    l.incoming.call.length = m.profile.callLength

/-- Independent secrets can vary at the same addresses. Both staged payloads
use the full 64 bytes and fit the 88-byte object. -/
def Inputs :=
  ∃ a b : View, let k := (0x10000 : Address) + 224
                let x := (0x11000 : Address)
                collect a k 32 ≠ collect b k 32 ∧ collect a x 32 ≠ collect b x 32 ∧
                (collect a k 32 ++ collect a x 32).length + 24 = 88 ∧
                (collect b k 32 ++ collect b x 32).length + 24 = 88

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

end Quic.Reseed.Registered
