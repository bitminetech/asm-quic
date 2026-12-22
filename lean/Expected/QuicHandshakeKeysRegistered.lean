import Expected.QuicHandshakeKeysLinked
import Expected.QuicHandshakeKeysMemory

namespace Quic.HandshakeKeys.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  saltAt : Address → Address
  secretAt : Address → Address
  installAt : Address → Address
  expandAt : Address → Address
  extractAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes both extractions, both traffic secrets, key installation, expansion and return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def child (p : Profile) := Quic.DeriveKeys.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.saltAt (l.entry + slide) = l.literal + slide ∧
  m.secretAt (l.entry + slide) = (Quic.DeriveSecret.Registered.linkMap m.profile).entry + slide ∧
  m.installAt (l.entry + slide) = (Quic.InstallKeys.Registered.linkMap m.profile).entry + slide ∧
  m.expandAt (l.entry + slide) = (Quic.ExpandLabel.Registered.linkMap m.profile).entry + slide ∧
  m.extractAt (l.entry + slide) = (Quic.HkdfExtract.Registered.linkMap m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) (b : Nat) : List Nat :=
  if p.stack = 8 then [b+29,b+54,b+82,b+103,b+150,b+171,b+15616,b+16662] else
  if p = .linuxRV then [b+44,b+66,b+88,b+102,b+140,b+154,b+12184,b+12982] else
    [b+40,b+60,b+80,b+96,b+128,b+144,b+15040,b+16112]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let b := child m.profile
  0x20000 + m.depth ≤ b.literals.toNat ∧ b.literals.toNat + 22 ≤ 2^64 ∧
    l.calls.length = 6 ∧ l.callers.length = 2 ∧
    rows.map (fun r => r.site.toNat) = offsets m.profile l.entry.toNat ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ b.entry.toNat ∧ b.entry.toNat < b.literals.toNat ∧
    b.literals.toNat + 22 ≤ l.entry.toNat ∧ l.entry.toNat + m.wrapper.length ≤ l.literal.toNat ∧
    l.literal.toNat + 183 ≤ 2^64

def sample : Args :=
  ⟨0x10000,0x12000,(linkMap m.profile).literal,(child m.profile).literals⟩

def roleByte (r : Bool) (a : Address) : BitVec 8 := if a.toNat = 65552 && r then 1 else 0

def labels := salt ++ emptyHash ++ List.replicate 64 0 ++ Side.client.label ++ Side.server.label ++
  List.replicate 24 0 ++ derivedLabel

def reader (r : Bool) (b : BitVec 8) : Quic.ExpandLabel.Reader := fun a =>
  if a.toNat < (child m.profile).literals.toNat then
    if a.toNat < 65560 then roleByte r a else b
  else if a.toNat < (linkMap m.profile).literal.toNat then
    Quic.DeriveKeys.labels[a.toNat - (child m.profile).literals.toNat]!.toBitVec
  else labels[a.toNat - (linkMap m.profile).literal.toNat]!.toBitVec

def Samples :=
  ∀ r (b : BitVec 8), ∀ n ≤ 7440, let p := sample m
    let x := input p n (reader m r b)
    Buffers 0x20000 m.depth p ∧ Constants p (reader m r b) ∧
    x.role = (if r then 1 else 0) ∧ Valid x ∧ (reference x).keys.length = 96 ∧
    (reference x).master.length = 32 ∧ x.shared ≠ (input p n (reader m r (b+1))).shared

def Limits := m.depth ≤ 1856 ∧ m.depth % 16 = 0 ∧
  (∀ base s, m.entry base s → m.count s ≤ 7440) ∧
  ∀ n ≤ 7440, m.budget n ≤ 2400000

def requirements : Requirements := Quic.Put24.Contract.requirements {
  image := m.wrapper
  loading := Relocated m ∧ PlacementOK m
  status := Total m
  capacity := Limits m ∧ Samples m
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

end Quic.HandshakeKeys.Registered
