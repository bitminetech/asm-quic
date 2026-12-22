import Expected.QuicFinMessageLinked
import Expected.QuicFinMessageMemory

namespace Quic.FinMessage.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  macAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes the header stores, full Finished MAC and ABI return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def macMap (p : Profile) := Quic.FinishedMac.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.macAt (l.entry + slide) = (macMap m.profile).entry + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) : List Nat :=
  if p.stack = 8 then [48,9350,13708] else
  if p = .linuxRV then [58,7134,10094] else [64,9040,13004]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.call :: l.callers
  let b := macMap m.profile
  l.callers.length = 2 ∧
    rows.map (fun r => r.site.toNat) = (offsets m.profile).map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ b.entry.toNat ∧ b.entry.toNat + 308 ≤ l.entry.toNat ∧
    l.entry.toNat + m.wrapper.length ≤ l.entry.toNat + (offsets m.profile)[1]! ∧
    l.entry.toNat + m.wrapper.length ≤ b.literal.toNat ∧ b.literal.toNat + 8 ≤ 2^64

def sample (aliasing : Bool) : Args :=
  ⟨0x10000,if aliasing then 0x14008 else 0x10078,0x13001,0x14004⟩

def Samples :=
  ∀ n ≤ 7440, ∀ aliasing : Bool, ∀ b : BitVec 8,
    let p := sample aliasing
    let x := inputs p n (fun _ => b)
    Buffers 0x20000 m.depth p ∧ (p.dst+4).toNat % 8 = 0 ∧ Valid x ∧
    (reference x).digest.length = 32 ∧ (reference x).message.length = 36 ∧
    x ≠ inputs p n (fun _ => b+1)

def Limits := m.depth ≤ 2032 ∧ m.depth % 16 = 0 ∧
  (∀ base s, m.entry base s → m.count s ≤ 7440) ∧
  ∀ n ≤ 7440, m.budget n ≤ 730040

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

end Quic.FinMessage.Registered
