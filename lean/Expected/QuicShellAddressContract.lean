import Expected.QuicPut24Contract
import Reference.QuicShellAddress

namespace Quic.ShellAddress.Registered

open Quic.Put24.Contract
open Quic.ShellSockaddr hiding Buffers EntryBuffers ByteResult

def linkedEntry : Profile → Address
  | .linuxArm => 0x252370
  | .linuxRV => 0x53e70
  | .linuxX86 => 0x242420
  | .macosArm => 0x100013e40
  | .macosX86 => 0x100014380
  | .windowsArm => 0x14001cc90
  | .windowsX86 => 0x14001f600

def linkedCalls : Profile → List Address
  | .linuxArm => [0x252568, 0x252584, 0x252744]
  | .linuxRV => [0x5400a, 0x54022, 0x541b8]
  | .linuxX86 => [0x2425c1, 0x2425de, 0x24273f]
  | .macosArm => [0x10001403c, 0x100014058, 0x10001420c]
  | .macosX86 => [0x10001453c, 0x100014559, 0x1000146b9]
  | .windowsArm => [0x14001cf04, 0x14001cf20, 0x14001d0e4]
  | .windowsX86 => [0x14001f826, 0x14001f844, 0x14001f9b6]

variable {p : Profile}

def continuation (l : Load p) := l.actualCall + BitVec.ofNat 64 p.callLength

structure Public where
  entry : Address
  buffers : Buffers
  stack : Address
  family : Family
  target : Address

structure Placement (l : Load p) (size : Nat) (k : Public) : Prop where
  entry : l.linkedEntry = linkedEntry p
  caller : l.linkedCall ∈ linkedCalls p
  actual : k.entry = l.actualEntry
  target : k.target = continuation l
  code : k.entry.toNat + size ≤ 2^64
  separate : ¬ Within k.entry size k.target

inductive Operand where
  | none
  | input (offset width : Nat)
  | stack
  | output (offset width : Nat)

structure Site where
  offset : Nat
  width : Nat
  data : Operand

def plus (a : Address) : Nat → Address
  | 0 => a
  | i + 1 => a + BitVec.ofNat 64 (i + 1)

def Site.event (k : Public) (s : Site) : TraceEvent :=
  let pc := k.entry + BitVec.ofNat 64 s.offset
  match s.data with
  | .none => (pc, none, none)
  | .input i n => (pc, some (plus k.buffers.input i, n), none)
  | .stack => (pc, some (k.stack, 8), none)
  | .output i n => (pc, none, some (plus k.buffers.output i, n))

def Site.safe (p : Profile) (family : Family) (size : Nat) (s : Site) : Bool :=
  0 < s.width && s.offset + s.width ≤ size &&
    match s.data with
    | .none => true
    | .input i n => 0 < n && i + n ≤ nativeLength family
    | .output i n => 0 < n && i + n ≤ 32
    | .stack => p.stack == 8

def PlanSafe (p : Profile) (family : Family) (size : Nat) (sites : List Site) : Prop :=
  sites.length ≤ 24 ∧ sites.all (Site.safe p family size) = true ∧
  (sites.filterMap fun s => match s.data with
    | .output i n => some (i,n)
    | _ => none).getLast? = some (match family with
      | .ipv4 => (16,4)
      | .ipv6 => if p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm then (16,16) else (24,8))

abbrev Memory := Address → BitVec 8

structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  os : OS
  image : List UInt8
  initial : Load profile → Initial → Prop
  key : Load profile → Initial → Public
  plan : Family → List Site
  fetched : Load profile → Initial → List TraceEvent → Final → Prop
  pc : Final → Option Address
  result : Final → Option Address
  input : Initial → Memory
  dest : Initial → Address
  before : Initial → Memory
  after : Final → Memory
  abi : Load profile → Initial → Final → Prop

namespace Model

variable (m : Model p)

def Trace (k : Public) : List TraceEvent := (m.plan k.family).map (Site.event k)

def Complete (l : Load p) (s : m.Initial) (es : List TraceEvent) (t : m.Final) :=
  m.fetched l s es t ∧ m.pc t = some (m.key l s).target ∧
    ∀ e ∈ es, e.1 ≠ (m.key l s).target

def All (claim : Load p → m.Initial → List TraceEvent → m.Final → Prop) :=
  ∀ l s es t, m.initial l s → m.Complete l s es t → claim l s es t

def Status := m.All fun _ _ _ t => m.result t = some status

def Capacity := m.All fun _ _ _ t => m.result t = some 0

def Written (l : Load p) (s : m.Initial) (t : m.Final) : Prop :=
  let k := m.key l s
  ∀ i : Fin 32, m.after t (m.dest s + BitVec.ofNat 64 i.val) =
    expectedByte k.family k.buffers (m.input s) i.val

def Frame (s : m.Initial) (t : m.Final) :=
  ∀ a, ¬ Within (m.dest s) 32 a → m.after t a = m.before s a

def Output := m.All fun l s _ t => m.Written l s t ∧ m.Frame s t
def Independent := m.All fun l s _ t => m.Written l s t
def Rollback := m.All fun _ s _ t => m.result t ≠ some 0 → m.after t = m.before s
def Footprint := m.All fun l s es _ =>
  let k := m.key l s
  Placement l m.image.length k ∧ EntryBuffers k.family k.buffers k.entry m.image.length ∧
  PlanSafe p k.family m.image.length (m.plan k.family) ∧ es = m.Trace k

def Commit := m.All fun l s es t =>
  es = m.Trace (m.key l s) ∧ m.Written l s t ∧ m.result t = some 0

def Bounded :=
  (∀ l s, m.initial l s → ∃ es t, m.Complete l s es t) ∧
    m.All fun _ _ es _ => es.length ≤ 24

def PublicTrace := ∀ l l' s s' es es' t t', m.initial l s → m.initial l' s' →
  m.Complete l s es t → m.Complete l' s' es' t' →
  m.key l s = m.key l' s' → es = es'

def PublicTiming := ∀ (cost : TraceEvent → Nat) l l' s s' es es' t t',
  m.initial l s → m.initial l' s' → m.Complete l s es t → m.Complete l' s' es' t' →
  m.key l s = m.key l' s' → (es.map cost).sum = (es'.map cost).sum

/-- This leaf only retires local instructions. Its model has no system-call,
allocation or notification transition. The last store completes the IP address. -/
def Interaction := m.All fun l s es t =>
  m.fetched l s es t ∧ es = m.Trace (m.key l s) ∧ m.Frame s t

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
end Quic.ShellAddress.Registered
