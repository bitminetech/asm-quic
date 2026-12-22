import Expected.QuicAppKeysLinked
import Expected.QuicAppKeysMemory

namespace Quic.AppKeys.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  trafficAt : Address → Address
  secretAt : Address → Address
  installAt : Address → Address
  nextAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes both traffic secrets, key installation, the receive update and return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def child (p : Profile) := Quic.DeriveKeys.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.trafficAt (l.entry + slide) = l.literal + slide ∧
  m.secretAt (l.entry + slide) = (Quic.DeriveSecret.Registered.linkMap m.profile).entry + slide ∧
  m.installAt (l.entry + slide) = (Quic.InstallKeys.Registered.linkMap m.profile).entry + slide ∧
  m.nextAt (l.entry + slide) = (Quic.NextRxKeys.Registered.linkMap m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) (b : Nat) : List Nat :=
  if p.stack = 8 then [b+40,b+71,b+95,b+100,b+11450,b+16123] else
  if p = .linuxRV then [b+46,b+68,b+82,b+86,b+9398,b+12574] else
    [b+44,b+64,b+80,b+84,b+11348,b+15608]

def update (p : Profile) := (Quic.NextRxKeys.Registered.linkMap p).literal

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let b := child m.profile
  0x20000 + m.depth ≤ b.literals.toNat ∧ b.literals.toNat + 22 ≤ 2^64 ∧
    l.calls.length = 4 ∧ l.callers.length = 2 ∧
    rows.map (fun r => r.site.toNat) = offsets m.profile l.entry.toNat ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ b.entry.toNat ∧ b.entry.toNat < b.literals.toNat ∧
    b.literals.toNat + 22 ≤ l.entry.toNat ∧ l.entry.toNat + m.wrapper.length ≤ l.literal.toNat ∧
    l.literal.toNat + 24 ≤ (update m.profile).toNat ∧ (update m.profile).toNat + 7 ≤ 2^64 ∧
    272 ≤ m.depth

def scratch (m : Model) : Nat :=
  0x20000 + m.depth - (if m.profile.stack = 8 then 240 else if m.profile = .linuxRV then 192 else 272)

def sample : Args :=
  ⟨0x10000,0x12000,(linkMap m.profile).literal,(child m.profile).literals,update m.profile,
    BitVec.ofNat 64 (scratch m)⟩

def roleByte (r : Bool) (a : Address) : BitVec 8 := if a.toNat = 65552 && r then 1 else 0

def labels := Side.client.label ++ Side.server.label

def reader (r : Bool) (b : BitVec 8) : Quic.ExpandLabel.Reader := fun a =>
  if a.toNat < (child m.profile).literals.toNat then
    if a.toNat < 65560 then roleByte r a else b
  else if a.toNat < (linkMap m.profile).literal.toNat then
    Quic.DeriveKeys.labels[a.toNat - (child m.profile).literals.toNat]!.toBitVec
  else if a.toNat < (update m.profile).toNat then
    labels[a.toNat - (linkMap m.profile).literal.toNat]!.toBitVec
  else Quic.NextRxKeys.label[a.toNat - (update m.profile).toNat]!.toBitVec

def Samples :=
  ∀ r (b : BitVec 8), ∀ n ≤ 7440, let p := sample m
    let x := input p n (reader m r b)
    Buffers 0x20000 m.depth p ∧ (0x20000 ≤ scratch m ∧ scratch m + 32 ≤ 0x20000 + m.depth) ∧ Constants p (reader m r b) ∧
    x.role = (if r then 1 else 0) ∧ Valid x ∧ (reference x).keys.length = 96 ∧
    (reference x).nextRx.length = 48 ∧ x.master ≠ (input p n (reader m r (b+1))).master

def Limits := m.depth ≤ 1936 ∧ m.depth % 16 = 0 ∧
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

end Quic.AppKeys.Registered
