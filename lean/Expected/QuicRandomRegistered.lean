import Expected.QuicRandomMemory

namespace Quic.Random.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  sha : List UInt8
  copy : List UInt8
  copyAt : Address → Address
  destination : Address → Address
  depth : Nat
  overhead : Nat
  perBlock : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- The ISA-specific run includes actual fetched steps, terminating SHA
and copy executions, the exact output and counter, frame preservation and register restoration. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Limits := m.depth ≤ 712 ∧ m.overhead ≤ 32 ∧ m.perBlock ≤ 5843

def child (p : Profile) := (Quic.TlsHash.Registered.linked p).child

def Relocated :=
  LoadPreserved m.profile ∧ (∀ slide,
    m.destination ((linkMap m.profile).entry + slide) = child m.profile + slide) ∧
    ∀ slide, m.copyAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).copyEntry + slide

/-- A simultaneous layout for the data, the deepest stack, and all three images. -/
def Geometry :=
  let l := linkMap m.profile
  let sha := child m.profile
  let sp := 0x20000 + m.profile.stack
  0x10000 + 264 ≤ 0x11000 ∧ 0x11000 + 7 + 257 ≤ sp - m.depth ∧
    sp + 8 ≤ l.copyEntry.toNat ∧ sp + 8 ≤ sha.toNat ∧ sha.toNat % 8 = 0 ∧
    l.copyEntry.toNat + m.copy.length ≤ l.entry.toNat ∧
    (l.entry.toNat + m.wrapper.length ≤ sha.toNat ∨ sha.toNat + m.sha.length ≤ l.copyEntry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64 ∧ sha.toNat + m.sha.length ≤ 2^64 ∧
    l.hash.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 139 else if m.profile = .linuxRV then 92 else 108) ∧
    l.copySite.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 206 else if m.profile = .linuxRV then 130 else 164) ∧
    l.incoming.length = 8 ∧ l.incoming.all (fun edge => edge.call.length == m.profile.callLength) = true

/-- Both secrets vary for each request, including zero and multi-block draws.
The concrete layouts cover every low three-bit destination address. -/
def Inputs :=
  ∃ a b : View, let k := (0x10000 : Address) + 224
                collect a k 32 ≠ collect b k 32 ∧ collect a (k+32) 8 ≠ collect b (k+32) 8 ∧
                ∀ n : Nat, ∀ i < 8, (n ≤ 257 → 0x11000 + i + n ≤ 0x20000 - 712) ∧
                  (draw (collect a k 32) 0 n).1.length = n ∧
                  (draw (collect b k 32) (-1) n).1.length = n ∧
                  (draw (collect b k 32) (-1) n).2 = -1 + BitVec.ofNat 64 ((n+31)/32)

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

end Quic.Random.Registered
