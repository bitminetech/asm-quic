import Expected.QuicExpandLabelLinked
import Expected.QuicExpandLabelMemory

namespace Quic.ExpandLabel.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  copyAt : Address → Address
  hmacAt : Address → Address
  expandAt : Address → Address
  shaAt : Address → Address
  depth : Nat
  Guest : Type
  Trace : Type
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Each run includes staging, the linked Expand call, output copy and wrapper return. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def child (p : Profile) := (Quic.TlsHash.Registered.linked p).child

def Targets (l : LinkMap) (slide : Address) :=
  m.copyAt (l.entry + slide) = l.copyEntry + slide ∧
  m.hmacAt (l.entry + slide) = l.hmacEntry + slide ∧
  m.expandAt (l.entry + slide) = l.expandEntry + slide ∧
  m.shaAt (l.entry + slide) = child m.profile + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) : List Nat :=
  if p.stack = 8 then [202,289,481,419,594,629,671,1112,1173,17911,18041,18358,18700,18992] else
  if p = .linuxRV then [88,246,334,462,432,612,638,668,1064,1100,15294,15412,15692,16066,16376]
  else [196,296,476,432,640,672,708,1216,1260,17728,17896,18208,18588,18932]

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.copies ++ [l.expand] ++ l.callers
  let sha := child m.profile
  rows.map (fun r => r.site.toNat) = (offsets m.profile).map (l.entry.toNat + ·) ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ l.copyEntry.toNat ∧ 0x20000 + m.depth ≤ sha.toNat ∧
    l.copyEntry.toNat < l.entry.toNat ∧
    sha.toNat % 8 = 0 ∧ sha.toNat < l.hmacEntry.toNat ∧ l.hmacEntry.toNat < l.expandEntry.toNat ∧
    (l.entry.toNat + m.wrapper.length ≤ sha.toNat ∨ l.expandEntry.toNat + 32 ≤ l.copyEntry.toNat) ∧
    l.entry.toNat + m.wrapper.length ≤ 2^64

def sample (l c n : Nat) : Args :=
  ⟨0x11000, if l = 0 then 0 else 0x11021, BitVec.ofNat 64 l,
    if c = 0 then 0 else 0x11043, BitVec.ofNat 64 c, BitVec.ofNat 64 n,
    if n = 0 then 0 else 0x11000⟩

def Samples :=
  ∀ l ≤ 32, ∀ c ≤ 32, ∀ n ≤ 64, ∀ b : BitVec 8,
    let p := sample l c n
    Buffers 0x20000 m.depth p ∧ Admitted (input p (fun _ => b)) ∧
    (reference (input p (fun _ => b))).length = n ∧
    input p (fun _ => b) ≠ input p (fun _ => b+1)

def Limits := m.depth ≤ 1520 ∧ m.depth % 16 = 0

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

end Quic.ExpandLabel.Registered
