import Expected.QuicFinishedMacLinked
import Expected.QuicFinishedMacMemory

namespace Quic.FinishedMac.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  hashAt : Address → Address
  expandAt : Address → Address
  copyAt : Address → Address
  hmacAt : Address → Address
  literalAt : Address → Address
  keyOffset : Nat
  shaAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes expansion, transcript hashing, digest copy, HMAC and ABI return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def hashMap (p : Profile) := Quic.TlsHash.Registered.linked p
def expandMap (p : Profile) := Quic.ExpandLabel.Registered.linkMap p

def Targets (l : LinkMap) (slide : Address) :=
  m.hashAt (l.entry + slide) = (hashMap m.profile).entry + slide ∧
  m.expandAt (l.entry + slide) = (expandMap m.profile).entry + slide ∧
  m.copyAt (l.entry + slide) = (expandMap m.profile).copyEntry + slide ∧
  m.hmacAt (l.entry + slide) = (expandMap m.profile).hmacEntry + slide ∧
  m.literalAt (l.entry + slide) = l.literal + slide ∧
  m.shaAt (l.entry + slide) = (hashMap m.profile).child + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) : List Nat :=
  if p.stack = 8 then [105,113,174,238,2880,11749] else
  if p = .linuxRV then [84,90,120,188,2906,9662] else [136,144,188,272,3104,11668]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let h := hashMap m.profile
  let b := expandMap m.profile
  l.calls.length = 4 ∧ l.callers.length = 2 ∧ l.literal.toNat + 8 ≤ 2^64 ∧
  l.entry.toNat + m.wrapper.length ≤ l.literal.toNat ∧ h.child.toNat < b.hmacEntry.toNat ∧
  rows.map (fun r => r.site.toNat) = (offsets m.profile).map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ b.copyEntry.toNat ∧ 0x20000 + m.depth ≤ h.child.toNat ∧
    b.copyEntry.toNat < b.entry.toNat ∧ b.entry.toNat + 568 ≤ h.entry.toNat ∧
    h.entry.toNat + 80 ≤ l.entry.toNat ∧ h.child.toNat % 8 = 0 ∧
    (l.entry.toNat + m.wrapper.length ≤ h.child.toNat ∨ b.expandEntry.toNat + 32 ≤ b.copyEntry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64

def sample (off : Nat) (aliasing : Bool) : Args :=
  ⟨0x10000,0x10058,0x13001,if aliasing then 0x10058 else 0x14000,
    BitVec.ofNat 64 (0x20000+off),BitVec.ofNat 64 (0x20000+off+56)⟩

def Samples :=
  ∀ n ≤ 7440, ∀ aliasing : Bool, ∀ b : BitVec 8,
    let p := sample m.keyOffset aliasing
    let x := inputs p n (fun _ => b)
    Buffers 0x20000 m.depth p ∧ Valid x ∧
    (reference x).digest.length = 32 ∧ (reference x).mac.length = 32 ∧
    x ≠ inputs p n (fun _ => b+1)

def Limits := m.depth ≤ 1920 ∧ m.depth % 16 = 0 ∧ m.keyOffset+88 ≤ m.depth ∧
  (∀ base s, m.entry base s → m.count s ≤ 7440) ∧
  ∀ n ≤ 7440, m.budget n ≤ 730000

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

end Quic.FinishedMac.Registered
