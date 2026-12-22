import Expected.QuicHkdfExtractLinked
import Expected.QuicHkdfExtractMemory

namespace Quic.HkdfExtract.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  copyAt : Address → Address
  zeroAt : Address → Address
  hmacAt : Address → Address
  extractAt : Address → Address
  shaAt : Address → Address
  depth : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes both staging branches, the linked Extract call and the wrapper return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def child (p : Profile) := (Quic.TlsHash.Registered.linked p).child

def Targets (l : LinkMap) (slide : Address) :=
  m.copyAt (l.entry + slide) = l.copyEntry + slide ∧
  m.zeroAt (l.entry + slide) = l.zeroEntry + slide ∧
  m.hmacAt (l.entry + slide) = l.hmacEntry + slide ∧
  m.extractAt (l.entry + slide) = l.extractEntry + slide ∧
  m.shaAt (l.entry + slide) = child m.profile + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) : List Nat :=
  if p.stack = 8 then [103,134,196,284,348,781,923] else
  if p = .linuxRV then [72,86,116,198,266,668,778] else [128,148,196,300,384,904,1008]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := [l.zeroSalt,l.zeroIkm,l.copySalt,l.copyIkm,l.extract,l.handshake,l.master]
  let sha := child m.profile
  rows.map (fun r => r.site.toNat) = (offsets m.profile).map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ l.copyEntry.toNat ∧ 0x20000 + m.depth ≤ sha.toNat ∧
    l.copyEntry.toNat < l.zeroEntry.toNat ∧ l.zeroEntry.toNat < l.entry.toNat ∧
    sha.toNat % 8 = 0 ∧ sha.toNat < l.hmacEntry.toNat ∧ l.hmacEntry.toNat < l.extractEntry.toNat ∧
    (l.entry.toNat + m.wrapper.length ≤ sha.toNat ∨ l.extractEntry.toNat + 32 ≤ l.copyEntry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64

def sample (k i : Bool) : Quic.HkdfExtract.Inputs :=
  ⟨if k then 0x11000 else 0, if i then 0x11021 else 0, 0x11000⟩

def Samples :=
  ∀ k i : Bool, ∀ b : BitVec 8,
    let p := sample k i
    Buffers 0x20000 m.depth p ∧
    valid (input (fun _ => b) p.salt) ∧ valid (input (fun _ => b) p.ikm) ∧
    (reference (input (fun _ => b) p.salt) (input (fun _ => b) p.ikm)).length = 32 ∧
    (k = true → input (fun _ => b) p.salt ≠ input (fun _ => b+1) p.salt) ∧
    (i = true → input (fun _ => b) p.ikm ≠ input (fun _ => b+1) p.ikm)

def Limits := m.depth ≤ 1312 ∧ m.depth % 16 = 0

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

end Quic.HkdfExtract.Registered
