import Expected.QuicDeriveKeysLinked
import Expected.QuicDeriveKeysMemory

namespace Quic.DeriveKeys.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  poolAt : Address → Address
  expandAt : Address → Address
  depth : Nat
  budget : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes three linked expansions, IV padding and wrapper return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def expandMap (p : Profile) := Quic.ExpandLabel.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.poolAt (l.entry + slide) = l.literals + slide ∧
  m.expandAt (l.entry + slide) = (expandMap m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) : List Nat :=
  if p.stack = 8 then [50,85,127,585,646,18045,18062,18173,18587] else
  if p = .linuxRV then [52,78,108,512,550,15376,15386,15516,15938] else
    [64,96,132,652,696,17872,17884,18024,18512]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let b := expandMap m.profile
  0x20000 + m.depth ≤ l.literals.toNat ∧ l.literals.toNat + 22 ≤ 2^64 ∧
    l.calls.length = 3 ∧ l.callers.length = 6 ∧
    rows.map (fun r => r.site.toNat) = (offsets m.profile).map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ b.copyEntry.toNat ∧ b.copyEntry.toNat < b.entry.toNat ∧
    b.entry.toNat < l.entry.toNat ∧ l.entry.toNat + m.wrapper.length ≤ l.literals.toNat

def sample : Args := ⟨0x10000,0x10100,(linkMap m.profile).literals⟩

def reader (b : BitVec 8) : Quic.ExpandLabel.Reader := fun a =>
  if a.toNat < (sample m).pool.toNat then b else labels[a.toNat - (sample m).pool.toNat]!.toBitVec

def Samples :=
  ∀ b : BitVec 8, let p := sample m
    let x := secret p (reader m b)
    Buffers 0x20000 m.depth p ∧ LiteralBytes p (reader m b) ∧
    x.length = 32 ∧ (reference x).length = 48 ∧ x ≠ secret p (reader m (b+1))

def Limits := m.depth ≤ 1632 ∧ m.depth % 16 = 0 ∧ m.budget ≤ 286000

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

end Quic.DeriveKeys.Registered
