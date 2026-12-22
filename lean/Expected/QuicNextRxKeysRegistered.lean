import Expected.QuicNextRxKeysLinked
import Expected.QuicNextRxKeysMemory

namespace Quic.NextRxKeys.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  poolAt : Address → Address
  updateAt : Address → Address
  expandAt : Address → Address
  deriveAt : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes expansion, derivation, the retained header key and wrapper return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def child (p : Profile) := Quic.DeriveKeys.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.poolAt (l.entry + slide) = (child m.profile).literals + slide ∧
  m.updateAt (l.entry + slide) = l.literal + slide ∧
  m.expandAt (l.entry + slide) = (Quic.ExpandLabel.Registered.linkMap m.profile).entry + slide ∧
  m.deriveAt (l.entry + slide) = (child m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) (b : Nat) : List Nat :=
  if p.stack = 8 then [b+60,b+77,b-140,b+522] else
  if p = .linuxRV then [b+66,b+76,b-170,b+514] else
    [b+76,b+88,b-172,b+588]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let b := child m.profile
  0x20000 + m.depth ≤ b.literals.toNat ∧ b.literals.toNat + 22 ≤ 2^64 ∧
    l.calls.length = 2 ∧ l.callers.length = 2 ∧
    rows.map (fun r => r.site.toNat) = offsets m.profile l.entry.toNat ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ b.entry.toNat ∧ b.entry.toNat < b.literals.toNat ∧
    b.literals.toNat + 22 ≤ l.entry.toNat ∧ l.entry.toNat + m.wrapper.length ≤ l.literal.toNat ∧
    l.literal.toNat + 7 ≤ 2^64 ∧ 176 ≤ m.depth

def scratch (m : Model) : Nat :=
  0x20000 + m.depth - (if m.profile.stack = 8 then 144 else if m.profile = .linuxRV then 80 else 176)

def sample : Args :=
  ⟨0x10000,(linkMap m.profile).literal,(child m.profile).literals,BitVec.ofNat 64 (scratch m)⟩

def roleByte (r : Bool) (a : Address) : BitVec 8 := if a.toNat = 65552 && r then 1 else 0

def reader (r : Bool) (b : BitVec 8) : Quic.ExpandLabel.Reader := fun a =>
  if a.toNat < (child m.profile).literals.toNat then
    if a.toNat < 65560 then roleByte r a else b
  else if a.toNat < (linkMap m.profile).literal.toNat then
    Quic.DeriveKeys.labels[a.toNat - (child m.profile).literals.toNat]!.toBitVec
  else label[a.toNat - (linkMap m.profile).literal.toNat]!.toBitVec

def Samples :=
  ∀ r (b : BitVec 8), let p := sample m
    let x := input p (reader m r b)
    Buffers 0x20000 m.depth p ∧ Quic.ExpandLabel.collect (reader m r b) p.pool 22 = Quic.DeriveKeys.labels ∧
    Quic.ExpandLabel.collect (reader m r b) p.ku 7 = label ∧
    x.role = (if r then 1 else 0) ∧ Valid x ∧ (reference x).length = 48 ∧
    peer x ≠ peer (input p (reader m r (b+1)))

def Limits := m.depth ≤ 1824 ∧ m.depth % 16 = 0 ∧ m.budget ≤ 382000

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

end Quic.NextRxKeys.Registered
