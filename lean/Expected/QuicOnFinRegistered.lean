import Expected.QuicOnFinLinked
import Expected.QuicOnFinMemory

namespace Quic.OnFin.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  macAt : Address → Address
  equalAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes the length test and ABI return. A 32-byte body also takes the MAC and equality paths. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def macMap (p : Profile) := Quic.FinishedMac.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.macAt (l.entry + slide) = (macMap m.profile).entry + slide ∧
  m.equalAt (l.entry + slide) = l.equalEntry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) : List Nat :=
  if p.stack = 8 then [69,158,5672] else
  if p = .linuxRV then [62,126,3840] else [68,136,5152]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let b := macMap m.profile
  l.calls.length = 2 ∧ l.callers.length = 1 ∧
    rows.map (fun r => r.site.toNat) = (offsets m.profile).map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ l.equalEntry.toNat ∧ l.equalEntry.toNat + 128 ≤ b.entry.toNat ∧
    b.entry.toNat + 308 ≤ l.entry.toNat ∧
    l.entry.toNat + m.wrapper.length ≤ l.entry.toNat + (offsets m.profile)[2]! ∧
    l.entry.toNat + m.wrapper.length ≤ b.literal.toNat ∧ b.literal.toNat + 8 ≤ 2^64

def sample (aliasing : Bool) (k : Nat) : Args :=
  let wire : Address := if aliasing then 0x10268 else 0x14003
  ⟨0x10000,0x10078,0x13001,wire,wire + BitVec.ofNat 64 k⟩

def Samples :=
  ∀ n ≤ 7440, ∀ k ≤ 64, ∀ aliasing : Bool, ∀ b : BitVec 8,
    let p := sample aliasing k
    let x := inputs p n (fun _ => b)
    Buffers 0x20000 m.depth p ∧ length p = k ∧ Valid x ∧
    x ≠ inputs p n (fun _ => b+1) ∧
    (∀ wire, reference x wire = 0 ↔ wire = (Quic.FinishedMac.reference x).mac) ∧
    (∀ wire : List UInt8, wire.length ≠ 32 → reference x wire = 306) ∧
    (∀ wire : List UInt8, wire.length = 32 → wire ≠ (Quic.FinishedMac.reference x).mac → reference x wire = 307)

def Limits := m.depth ≤ 2112 ∧ m.depth % 16 = 0 ∧
  (∀ base s, m.entry base s → m.count s ≤ 7440) ∧
  ∀ n ≤ 7440, m.budget n ≤ 730600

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

end Quic.OnFin.Registered
