import Expected.QuicInitialDeriveLinked
import Expected.QuicInitialDeriveMemory

namespace Quic.InitialDerive.Registered
open Quic.Baseline Quic.Put24.Contract

structure Model where
  profile : Profile
  wrapper : List UInt8
  copyAt : Address → Address
  extractAt : Address → Address
  expandAt : Address → Address
  deriveAt : Address → Address
  poolAt : Address → Address
  depth : Nat
  budget : Nat → Nat
  Guest : Type
  Trace : Type
  count : Guest → Nat
  entry : Address → Guest → Prop
  visible : Guest → Guest → Prop
  run : Address → Guest → Trace → Prop

variable (m : Model)

/-- Both output halves and the ABI return are part of the same run. -/
def Total := ∀ base s, m.entry base s → ∃ trace, m.run base s trace

def Paired := ∀ base s t, m.entry base s → m.entry base t → m.visible s t →
  ∃ trace, m.run base s trace ∧ m.run base t trace

def Timing := ∀ price : m.Trace → Nat, ∀ base s t,
  m.entry base s → m.entry base t → m.visible s t →
    ∃ a b, m.run base s a ∧ m.run base t b ∧ price a = price b

def Targets (l : LinkMap) (slide : Address) :=
  m.copyAt (l.entry + slide) = (Quic.HkdfExtract.Registered.linkMap m.profile).copyEntry + slide ∧
  m.extractAt (l.entry + slide) = (Quic.HkdfExtract.Registered.linkMap m.profile).extractEntry + slide ∧
  m.expandAt (l.entry + slide) = (Quic.ExpandLabel.Registered.linkMap m.profile).entry + slide ∧
  m.deriveAt (l.entry + slide) = (Quic.DeriveKeys.Registered.linkMap m.profile).entry + slide ∧
  m.poolAt (l.entry + slide) = l.pool + slide

def Relocated := LoadPreserved m.profile ∧ ∀ slide, Targets m (linkMap m.profile) slide

def offsets (p : Profile) : List Nat :=
  if p.stack = 8 then [110,215,284,328,345,389,406] else
  if p = .linuxRV then [78,168,236,264,272,300,310] else [120,252,336,368,380,412,424]

def callerOffsets (p : Profile) : Nat × Nat :=
  if p.stack = 8 then (40,49449) else
  if p = .linuxRV then (48,41200) else (36,48872)

def PlacementOK :=
  let l := linkMap m.profile
  let rows := l.calls ++ l.callers
  let c := callerOffsets m.profile
  let src := Quic.HkdfExtract.Registered.linkMap m.profile
  let exp := Quic.ExpandLabel.Registered.linkMap m.profile
  let dk := Quic.DeriveKeys.Registered.linkMap m.profile
  l.calls.length = 7 ∧ l.callers.length = 2 ∧
    l.calls.map (fun r => r.site.toNat) = (offsets m.profile).map (l.entry.toNat + ·) ∧
    l.callers.map (fun r => r.site.toNat) = [l.entry.toNat - c.1,l.entry.toNat + c.2] ∧
    rows.all (fun r => r.call.length == m.profile.callLength && !r.setup.isEmpty && !r.resume.isEmpty) = true ∧
    0x20000 + m.depth ≤ src.copyEntry.toNat ∧ src.copyEntry.toNat + 128 ≤ exp.entry.toNat ∧
    exp.entry.toNat + (Quic.ExpandLabel.Registered.fetchImage m.profile).length ≤ dk.entry.toNat ∧
    dk.entry.toNat + (Quic.DeriveKeys.Registered.fetchImage m.profile).length ≤ l.entry.toNat ∧
    l.entry.toNat + m.wrapper.length ≤ l.pool.toNat ∧ l.pool.toNat + 60 ≤ 2^64

def sample : Args := ⟨0x10000,0x11000,0x12000⟩

def Workspaces (depth shift k : Nat) :=
  ∀ side, Quic.ExpandLabel.Buffers (Quic.HkdfExtract.atByte 0x20000 shift) (depth-shift)
    (expand sample (Quic.HkdfExtract.atByte 0x20000 k) (Quic.HkdfExtract.atByte 0x20000 (k+32)) side) ∧
    Quic.DeriveKeys.Buffers 0x20000 depth
      (derive sample (Quic.HkdfExtract.atByte 0x20000 (k+32)) side)

def Samples :=
  Workspaces 1536 96 1664 ∧ Workspaces 1504 96 1600 ∧ Workspaces 1632 112 1840 ∧
  ∀ n ≤ 20, ∀ b : BitVec 8,
    let data := input sample n (fun _ => b)
    Buffers 0x20000 m.depth sample ∧ data.length = n ∧
    (n ≠ 0 → data ≠ input sample n (fun _ => b+1)) ∧
    (reference data).length = 96

def Limits := m.depth ≤ 2048 ∧ m.depth % 16 = 0 ∧
  (∀ base s, m.entry base s → m.count s ≤ 20) ∧
  ∀ n ≤ 20, m.budget n ≤ 786000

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

end Quic.InitialDerive.Registered
