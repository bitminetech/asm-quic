import Expected.QuicPeerIDOkMemory

namespace Quic.PeerIDOk.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  sha : List UInt8
  copy : List UInt8
  copyAt : Address → Address
  destination : Address → Address
  depth : Nat
  compareAt : Address → Address
  equalAt : Address → Address
  hashSteps : Nat → Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- The ISA-specific run includes actual fetched steps, terminating SHA
and copy executions, the comparison result, frame preservation and register restoration. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Limits := m.depth ≤ 856 ∧ ∀ n ≤ 128, m.hashSteps n ≤ 16000

def tailEntry (p : Profile) := (linkMap p).copyEntry +
  (if p.stack = 8 then 32 else 112)

def child (p : Profile) := (Quic.TlsHash.Registered.linked p).child

def Relocated :=
  LoadPreserved m.profile ∧ (∀ slide,
    m.destination ((linkMap m.profile).entry + slide) = child m.profile + slide) ∧
    (∀ slide, m.copyAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).copyEntry + slide) ∧
    (∀ slide, m.compareAt ((linkMap m.profile).entry + slide) = (linkMap m.profile).compareEntry + slide) ∧
    (∀ slide, m.equalAt ((linkMap m.profile).entry + slide) = tailEntry m.profile + slide)

/-- A simultaneous layout for the data, the deepest stack, and all five images. -/
def Geometry :=
  let l := linkMap m.profile
  let sha := child m.profile
  let sp := 0x20000 + m.profile.stack
  0x10000 + 704 ≤ sp - m.depth ∧
    sp + 8 ≤ l.copyEntry.toNat ∧ sp + 8 ≤ sha.toNat ∧ sha.toNat % 8 = 0 ∧
    l.copyEntry.toNat + m.copy.length ≤ (tailEntry m.profile).toNat ∧
    (tailEntry m.profile).toNat + 68 ≤ l.compareEntry.toNat ∧
    l.compareEntry.toNat + 48 ≤ l.entry.toNat ∧
    (l.entry.toNat + m.wrapper.length ≤ sha.toNat ∨ sha.toNat + m.sha.length ≤ l.copyEntry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64 ∧ sha.toNat + m.sha.length ≤ 2^64 ∧
    l.hash.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 281 else if m.profile = .linuxRV then 234 else 316) ∧
    l.shortCopy.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 103 else if m.profile = .linuxRV then 72 else 92) ∧
    l.longCopy.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 221 else if m.profile = .linuxRV then 168 else 232) ∧
    l.compareSite.site.toNat = l.entry.toNat +
      (if m.profile.stack = 8 then 357 else if m.profile = .linuxRV then 266 else 356) ∧
    l.incoming.length = 1 ∧ l.incoming.all (fun edge => edge.call.length == m.profile.callLength) = true

/-- For every allowed host key length the derived identifier fits the TLS
field, and both comparison results occur. Byte contents may differ at fixed lengths. -/
def Inputs :=
  ∃ a b : View, ∀ n ≤ 128, ∀ k ≤ 48,
    let host := collect a 0x10140 n
    let other := collect b 0x10140 n
    (0 < n → host ≠ other) ∧ (0 < k → collect a 0x10290 k ≠ collect b 0x10290 k) ∧
    (peerID host).length ≤ 48 ∧ reference host (peerID host) = 1 ∧ reference host [] = 0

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

end Quic.PeerIDOk.Registered
