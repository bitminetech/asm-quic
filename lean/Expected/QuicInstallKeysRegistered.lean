import Expected.QuicInstallKeysLinked
import Expected.QuicInstallKeysMemory

namespace Quic.InstallKeys.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  poolAt : Address → Address
  deriveAt : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes two derivations, the flag update and wrapper return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def child (p : Profile) := Quic.DeriveKeys.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.poolAt (l.entry + slide) = (child m.profile).literals + slide ∧
  m.deriveAt (l.entry + slide) = (child m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) (b : Nat) : List Nat :=
  if p.stack = 8 then [b+61,b+78,b-217,b-33] else
  if p = .linuxRV then [b+64,b+74,b-218,b-46] else
    [b+64,b+76,b-208,b-48]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let b := child m.profile
  0x20000 + m.depth ≤ b.literals.toNat ∧ b.literals.toNat + 22 ≤ 2^64 ∧
    l.calls.length = 2 ∧ l.callers.length = 2 ∧
    rows.map (fun r => r.site.toNat) = offsets m.profile l.entry.toNat ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ b.entry.toNat ∧ b.entry.toNat < b.literals.toNat ∧
    b.literals.toNat + 22 ≤ l.entry.toNat ∧ l.entry.toNat + m.wrapper.length ≤ 2^64

open Quic.Space (PacketNumberSpace)

def sample (k : PacketNumberSpace) : Args :=
  ⟨0x10000,match k with | .initial => 0 | .handshake => 1 | .applicationData => 2,
    0x11000,0x11100,(child m.profile).literals⟩

def roleByte (r : Bool) (a : Address) : BitVec 8 := if a.toNat = 65552 && r then 1 else 0

def reader (r : Bool) (b : BitVec 8) : Quic.ExpandLabel.Reader := fun a =>
  if a.toNat < (child m.profile).literals.toNat then
    if a.toNat < 65560 then roleByte r a else b
  else Quic.DeriveKeys.labels[a.toNat - (child m.profile).literals.toNat]!.toBitVec

def Samples :=
  ∀ k r (b : BitVec 8), let p := sample m k
    let x := input p (reader m r b)
    Buffers 0x20000 m.depth p ∧ Quic.ExpandLabel.collect (reader m r b) p.pool 22 = Quic.DeriveKeys.labels ∧
    x.space = k ∧ x.role = (if r then 1 else 0) ∧ Valid x ∧ (reference x).keys.length = 96 ∧
    x.client ≠ (input p (reader m r (b+1))).client

def Limits := m.depth ≤ 1744 ∧ m.depth % 16 = 0 ∧ m.budget ≤ 572000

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

end Quic.InstallKeys.Registered
