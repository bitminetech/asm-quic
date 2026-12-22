import Expected.QuicKeyUpdateLinked
import Expected.QuicKeyUpdateMemory

namespace Quic.KeyUpdate.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  poolAt : Address → Address
  updateAt : Address → Address
  expandAt : Address → Address
  copyAt : Address → Address
  nextAt : Address → Address
  deriveAt : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes four copies, both expansions, transmit and next receive derivations, and return. -/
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
  m.copyAt (l.entry + slide) = (Quic.ExpandLabel.Registered.linkMap m.profile).copyEntry + slide ∧
  m.nextAt (l.entry + slide) = (Quic.NextRxKeys.Registered.linkMap m.profile).entry + slide ∧
  m.deriveAt (l.entry + slide) = (child m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) (b : Nat) : List Nat :=
  if p.stack = 8 then [b+71,b+146,b+224,b+273,b+363,b+394,b+35923,b+54159] else
  if p = .linuxRV then [b+60,b+142,b+232,b+260,b+354,b+370,b+29422,b+44822] else
    [b+76,b+176,b+276,b+320,b+432,b+444,b+35280,b+53184]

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
    l.literal.toNat + 7 ≤ 2^64 ∧ 320 ≤ m.depth

def scratch (m : Model) : Nat :=
  0x20000 + m.depth - (if m.profile.stack = 8 then 112 else if m.profile = .linuxRV then 48 else 144)

def nextScratch (m : Model) : Nat :=
  0x20000 + m.depth - (if m.profile.stack = 8 then 288 else if m.profile = .linuxRV then 240 else 320)

def sample : Args :=
  ⟨0x10000,(linkMap m.profile).literal,(child m.profile).literals,BitVec.ofNat 64 (scratch m),BitVec.ofNat 64 (nextScratch m)⟩

def roleByte (r : Bool) (a : Address) : BitVec 8 := if a.toNat = 65552 && r then 1 else 0

def phaseByte (q : Bool) (a : Address) : BitVec 8 := if a.toNat = 67528 && q then 1 else 0

def reader (r q : Bool) (b : BitVec 8) : Quic.ExpandLabel.Reader := fun a =>
  if a.toNat < (child m.profile).literals.toNat then
    if a.toNat < 65560 then roleByte r a else
    if 67528 ≤ a.toNat ∧ a.toNat < 67536 then phaseByte q a else b
  else if a.toNat < (linkMap m.profile).literal.toNat then
    Quic.DeriveKeys.labels[a.toNat - (child m.profile).literals.toNat]!.toBitVec
  else Quic.NextRxKeys.label[a.toNat - (linkMap m.profile).literal.toNat]!.toBitVec

def Samples :=
  ∀ r q (b : BitVec 8), let p := sample m
    let x := input p (reader m r q b)
    Buffers 0x20000 m.depth p ∧ Constants p (reader m r q b) ∧
    x.role = (if r then 1 else 0) ∧ x.phase = (if q then 1 else 0) ∧ Valid x ∧
    (reference x).tx.length = 48 ∧ (reference x).nextRx.length = 48 ∧
    x.client ≠ (input p (reader m r q (b+1))).client

def Limits := m.depth ≤ 1984 ∧ m.depth % 16 = 0 ∧ m.budget ≤ 860000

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

end Quic.KeyUpdate.Registered
