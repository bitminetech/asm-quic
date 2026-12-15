import Expected.QuicPut24Contract
import Reference.QuicShellInit

namespace Quic.ShellInit.Registered

open Quic.Put24.Contract
open Quic.ShellSockaddr (Address TraceEvent OS Span Within Apart)

def linkedEntry : Profile → Address
  | .linuxArm => 0x252440
  | .linuxRV => 0x53f70
  | .linuxX86 => 0x242530
  | .macosArm => 0x100013e90
  | .macosX86 => 0x1000143d0
  | .windowsArm => 0x14001cd50
  | .windowsX86 => 0x14001f6a0

def linkedCalls : Profile → List Address
  | .linuxArm => [0x23f348]
  | .linuxRV => [0x43c10]
  | .linuxX86 => [0x22f034]
  | .macosArm => [0x100000e40]
  | .macosX86 => [0x100000f4d]
  | .windowsArm => [0x140001cc8]
  | .windowsX86 => [0x140001eba]

variable {p : Profile}

def continuation (l : Load p) := l.actualCall + BitVec.ofNat 64 p.callLength

structure Public where
  entry : Address
  ctx : Address
  stack : Address
  extent : Nat
  target : Address

structure Placement (l : Load p) (size : Nat) (k : Public) : Prop where
  entry : l.linkedEntry = linkedEntry p
  caller : l.linkedCall ∈ linkedCalls p
  actual : k.entry = l.actualEntry
  target : k.target = continuation l
  code : k.entry.toNat + size ≤ 2^64
  separate : ¬ Within k.entry size k.target

def frameSize : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 0

def frameBase (p : Profile) (sp : Address) := sp - BitVec.ofNat 64 (frameSize p)

def Geometry (p : Profile) (k : Public) (size : Nat) :=
  Region k.ctx k.extent k.entry size (frameBase p k.stack) (frameSize p + p.stack) ∧
    frameSize p ≤ k.stack.toNat

inductive Operand where
  | none | header | count
  | saved (write : Bool) (offset width : Nat)

structure Site where
  offset : Nat
  width : Nat
  data : Operand

def Site.event (p : Profile) (k : Public) (s : Site) : TraceEvent :=
  let pc := k.entry + BitVec.ofNat 64 s.offset
  match s.data with
  | .none => (pc, none, none)
  | .header => (pc, some (k.ctx, 8), none)
  | .count => (pc, none, some (k.ctx + 8, 8))
  | .saved write off n =>
    let addr := frameBase p k.stack + BitVec.ofNat 64 off
    if write then (pc, none, some (addr, n)) else (pc, some (addr, n), none)

def Site.safe (p : Profile) (short : Bool) (size : Nat) (s : Site) : Bool :=
  0 < s.width && s.offset + s.width ≤ size &&
    match s.data with
    | .none | .header => true
    | .count => !short
    | .saved write off n => 0 < n && off + n ≤ frameSize p + (if write then 0 else p.stack)

def PlanSafe (p : Profile) (short : Bool) (size : Nat) (sites : List Site) : Prop :=
  sites.length ≤ 37 ∧ sites.all (Site.safe p short size) = true ∧
  (sites.filter fun s => match s.data with | .count => true | _ => false).length =
    (if short then 0 else 1)

structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  os : OS
  image : List UInt8
  initial : Load profile → Initial → Prop
  key : Load profile → Initial → Public
  plan : Bool → List Site
  fetched : Load profile → Initial → List TraceEvent → Final → Prop
  pc : Final → Option Address
  result : Final → Option Address
  dest : Initial → Address
  scratch : Initial → Address
  before : Initial → MemoryView
  after : Final → MemoryView
  abi : Load profile → Initial → Final → Prop

namespace Model

variable (m : Model p)

def Trace (k : Public) : List TraceEvent := (m.plan (decide (k.extent < required))).map (Site.event p k)

def Complete (l : Load p) (s : m.Initial) (es : List TraceEvent) (t : m.Final) :=
  m.fetched l s es t ∧ m.pc t = some (m.key l s).target ∧
    ∀ e ∈ es, e.1 ≠ (m.key l s).target

def All (claim : Load p → m.Initial → List TraceEvent → m.Final → Prop) :=
  ∀ l s es t, m.initial l s → m.Complete l s es t → claim l s es t

def Status := m.All fun l s _ t => m.result t = some (ShellInit.result (m.key l s).extent)
def Capacity := m.All fun l s _ t => required ≤ (m.key l s).extent → m.result t = some 0

def Wrote (l : Load p) (s : m.Initial) (t : m.Final) :=
  Written (m.key l s).extent (m.dest s) (m.after t)

def Preserved (l : Load p) (s : m.Initial) (t : m.Final) :=
  Frame (m.key l s).extent (m.dest s) (m.scratch s) (frameSize p) (m.before s) (m.after t)

def Output := m.All fun l s _ t => m.Wrote l s t ∧ m.Preserved l s t
def Independent := m.All fun l s _ t => m.Wrote l s t
def Rollback := m.All fun _ s _ t => m.result t ≠ some 0 →
  ∀ a, ¬ Within (m.scratch s) (frameSize p) a → m.after t a = m.before s a
def Footprint := m.All fun l s es _ =>
  let k := m.key l s
  Placement l m.image.length k ∧ Geometry p k m.image.length ∧
  PlanSafe p (decide (k.extent < required)) m.image.length (m.plan (decide (k.extent < required))) ∧
    es = m.Trace k

def Commit := m.All fun l s es t =>
  es = m.Trace (m.key l s) ∧ (required ≤ (m.key l s).extent → m.result t = some 0) ∧ m.Wrote l s t

def Bounded :=
  (∀ l s, m.initial l s → ∃ es t, m.Complete l s es t) ∧
    m.All fun _ _ es _ => es.length ≤ 37

def PublicTrace := ∀ l l' s s' es es' t t', m.initial l s → m.initial l' s' →
  m.Complete l s es t → m.Complete l' s' es' t' →
  m.key l s = m.key l' s' → es = es'

def PublicTiming := ∀ (cost : TraceEvent → Nat) l l' s s' es es' t t',
  m.initial l s → m.initial l' s' → m.Complete l s es t → m.Complete l' s' es' t' →
  m.key l s = m.key l' s' → (es.map cost).sum = (es'.map cost).sum

/-- This leaf only retires local instructions. Its model has no system-call,
allocation or notification transition. It neither opens nor closes a socket. -/
def Interaction := m.All fun l s es t =>
  m.fetched l s es t ∧ es = m.Trace (m.key l s) ∧ m.Preserved l s t

def Disclosure := m.Status ∧ m.Output ∧ m.Interaction

def Requirements : Quic.Baseline.Requirements := requirements {
  image := m.image
  loading := LoadPreserved p
  status := m.Status
  capacity := m.Capacity
  output := m.Output
  independence := m.Independent
  rollback := m.Rollback
  commits := m.Commit
  footprint := m.Footprint
  abi := m.All fun l s _ t => m.abi l s t
  execution := m.Bounded
  trace := m.PublicTrace
  disclosure := m.Disclosure
  timing := m.PublicTiming
  interaction := m.Interaction }

end Model
end Quic.ShellInit.Registered
