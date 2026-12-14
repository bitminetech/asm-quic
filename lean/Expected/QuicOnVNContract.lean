import Expected.QuicPut24Contract
import Reference.QuicOnVN

namespace Quic.OnVN

open Quic.Baseline
open Quic.Put24.Contract (Profile Load AllowsConcurrent Event Access Fits)

def atOffset (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 i

def connectionSize : Nat := 0x9d8

def roleOffset : Nat := 16
def stateOffset : Nat := 8
def flagsOffset : Nat := 72
def errorOffset : Nat := 80
def reasonOffset : Nat := 88
def ptoOffset : Nat := 0x8f8
def lossOffset : Nat := 0x900
def closeOffset : Nat := 0x920
def pingOffset : Nat := 0x928

def readConnection (read : Word → Word) (base : Word) : Connection :=
  ⟨read (atOffset base roleOffset), read (atOffset base stateOffset),
   read (atOffset base flagsOffset), read (atOffset base errorOffset),
   read (atOffset base reasonOffset), read (atOffset base ptoOffset),
   read (atOffset base lossOffset), read (atOffset base closeOffset),
   read (atOffset base pingOffset)⟩

def versionOne (a b c d : UInt8) : Bool := a == 0 && b == 0 && c == 0 && d == 1

def containsOne : List UInt8 → Bool
  | a :: b :: c :: d :: rest => versionOne a b c d || containsOne rest
  | _ => false

def eligible (c : Connection) : Bool :=
  c.role == 0 && c.state == 1 && (c.flags &&& 6144) == 0

def properExtent (extent : Nat) : Bool := decide (extent ≠ 0 ∧ extent % 4 = 0)

def abandons (wire : List UInt8) (before : Connection) : Bool :=
  properExtent wire.length && eligible before && !containsOne wire

def fields (c : Connection) : List (Nat × Word) :=
  [(flagsOffset, c.flags), (stateOffset, c.state), (errorOffset, c.error),
   (reasonOffset, c.reason), (ptoOffset, c.ptoCount), (lossOffset, c.lossAt),
   (closeOffset, c.closeAt), (pingOffset, c.pingAt)]

def referenceWrites (wire : List UInt8) (before : Connection) : List (Nat × Word) :=
  let after := (reference wire before).2
  if after.state ≠ before.state then fields after else []

def wireBytes (read : Address → UInt8) (start : Address) : Nat → List UInt8
  | 0 => []
  | n + 1 => read start :: wireBytes read (start + 1) n

def prefixLength : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 4
  | _ => 8

def alignedLinkedEntry : Profile → Word
  | .linuxArm => 0x255970
  | .macosArm => 0x100016820
  | .windowsArm => 0x14001fad0
  | .linuxX86 => 0x2458f0
  | .macosX86 => 0x100017270
  | .windowsX86 => 0x140021740
  | .linuxRV => 0x598c0

def linkedEntry (p : Profile) : Word := atOffset (alignedLinkedEntry p) (prefixLength p)

def linkedCall : Profile → Word
  | .linuxArm => 0x255434
  | .macosArm => 0x1000162e4
  | .windowsArm => 0x14001f594
  | .linuxX86 => 0x245440
  | .macosX86 => 0x100016dc0
  | .windowsX86 => 0x140021290
  | .linuxRV => 0x59426

def bodyLength : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 136
  | .linuxRV => 136
  | _ => 147

def codeLength (p : Profile) : Nat := bodyLength p + if p = .linuxRV then 2 else 0

def returnAddress {p : Profile} (l : Load p) : Word := atOffset l.actualCall p.callLength

structure Public where
  entry : Word
  returnPC : Word
  versions : Word
  conn : Word
  extent : Word
  stack : Word
  bytes : List UInt8
  role : Word
  state : Word
  gates : Word
  deriving DecidableEq

def code (p : Profile) (k : Public) : Region := ⟨k.entry, codeLength p⟩
def versionsRegion (k : Public) : Region := ⟨k.versions, k.bytes.length⟩
def conn (k : Public) : Region := ⟨k.conn, connectionSize⟩
def extent (k : Public) : Region := ⟨k.extent, 8⟩
def stack (p : Profile) (k : Public) : Region := ⟨k.stack, p.stack⟩

def sharedLoans (p : Profile) (k : Public) : List Region :=
  [code p k, versionsRegion k, extent k, stack p k]

structure Geometry (p : Profile) (k : Public) : Prop where
  valid : ∀ r ∈ conn k :: sharedLoans p k, r.Valid
  separate : ∀ r ∈ sharedLoans p k, (conn k).Disjoint r
  resume : ¬ (code p k).Contains k.returnPC
  connAlign : k.conn.toNat % 8 = 0
  extentAlign : k.extent.toNat % 8 = 0
  shared : ∀ a ∈ sharedLoans p k, ∀ b ∈ sharedLoans p k, a ≠ b → a.Disjoint b

structure Borrowed (p : Profile) (k : Public) (outside : List (Region × Bool)) : Prop where
  readers : ∀ r ∈ sharedLoans p k, ∀ q ∈ outside, AllowsConcurrent r q.1 false q.2
  writer : ∀ q ∈ outside, AllowsConcurrent (conn k) q.1 true q.2

structure Observation where
  fetch : Event
  read : Option (Word × Nat)
  write : Option (Word × Nat)
  deriving DecidableEq

def Safe (p : Profile) (k : Public) (e : Observation) : Prop :=
  e.fetch.kind = .fetch ∧ 0 < e.fetch.width ∧ Fits (code p k) e.fetch ∧
  (∀ a n, e.read = some (a,n) →
    let read : Event := ⟨.read, a, n⟩
    Fits (versionsRegion k) read ∨ Fits (conn k) read ∨ Fits (extent k) read ∨ Fits (stack p k) read) ∧
  (∀ a n, e.write = some (a,n) → Fits (conn k) ⟨.write, a, n⟩)

def alignedCode (p : Profile) (k : Public) : Region :=
  ⟨k.entry, prefixLength p + codeLength p⟩

def alignedExtent (k : Public) : Region := ⟨k.extent, 16⟩

def datagramRegion (base : Word) (accessible : Nat) : Region := ⟨base, accessible⟩

def alignedShared (p : Profile) (k : Public) (base : Word) (accessible : Nat) : List Region :=
  [alignedCode p k, datagramRegion base accessible, alignedExtent k, stack p k]

structure AlignedGeometry (p : Profile) (k : Public) (base offset : Word) (accessible : Nat) : Prop where
  baseAlign : base.toNat % 8 = 0
  connAlign : k.conn.toNat % 8 = 0
  extentAlign : k.extent.toNat % 8 = 0
  offsetSmall : offset.toNat < 8
  cursor : k.versions = base + offset
  cursorNoWrap : base.toNat + offset.toNat < 2^64
  extentFits : offset.toNat + k.bytes.length ≤ accessible
  valid : ∀ r ∈ conn k :: alignedShared p k base accessible, r.Valid
  separate : ∀ r ∈ alignedShared p k base accessible, (conn k).Disjoint r
  resume : ¬ (alignedCode p k).Contains k.returnPC
  shared : ∀ a ∈ alignedShared p k base accessible,
    ∀ b ∈ alignedShared p k base accessible, a ≠ b → a.Disjoint b

structure AlignedBorrowed (p : Profile) (k : Public) (base : Word)
    (accessible : Nat) (outside : List (Region × Bool)) : Prop where
  readers : ∀ r ∈ alignedShared p k base accessible, ∀ q ∈ outside, AllowsConcurrent r q.1 false q.2
  writer : ∀ q ∈ outside, AllowsConcurrent (conn k) q.1 true q.2

def AlignedSafe (p : Profile) (k : Public) (e : Observation) : Prop :=
  e.fetch.kind = .fetch ∧ 0 < e.fetch.width ∧ Fits (alignedCode p k) e.fetch ∧
  (∀ a n, e.read = some (a,n) →
    let read : Event := ⟨.read, a, n⟩
    Fits (versionsRegion k) read ∨ Fits (conn k) read ∨ Fits (alignedExtent k) read ∨ Fits (stack p k) read) ∧
  (∀ a n, e.write = some (a,n) → Fits (conn k) ⟨.write, a, n⟩)

structure Machine (p : Profile) where
  State : Type
  Memory : Type
  image : List UInt8
  entry : Load p → State → Prop
  key : Load p → State → Public
  run : Load p → State → List Observation → State → Prop
  initialMemory : State → Memory
  status : State → Word
  returned : Load p → State → State → Prop
  read : State → Word → Word
  applyWrites : State → List (Nat × Word) → Memory
  normalEvents : List Observation → Prop

def Machine.WithPrefix {p} (body : Machine p) (image : List UInt8)
    (entry : Load p → body.State → Prop) (key : Load p → body.State → Public)
    (run : Load p → body.State → List Observation → body.State → Prop) : Machine p :=
  {body with
    image := image ++ body.image
    entry := entry
    key := key
    run := run
    normalEvents := fun events => ∀ e ∈ events, e.fetch.kind = .fetch}

def Machine.Results {p} (m : Machine p)
    (P : Load p → m.State → List Observation → m.State → Prop) : Prop :=
  ∀ l s tr t, m.entry l s → m.run l s tr t → P l s tr t

def Machine.Pairs {p} (m : Machine p) (P : List Observation → List Observation → Prop) : Prop :=
  ∀ l s tr t l' s' tr' t', m.entry l s → m.entry l' s' → m.run l s tr t →
    m.run l' s' tr' t' → m.key l s = m.key l' s' → P tr tr'

def Machine.expectedMemory {p} (m : Machine p) (l : Load p) (s : m.State) : m.Memory :=
  let k := m.key l s
  m.applyWrites s (referenceWrites k.bytes (readConnection (m.read s) k.conn))

def Machine.RequirementsWithFootprint {p} (m : Machine p) (footprint : Prop) (setupSteps : Nat := 40) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := Quic.Put24.Contract.LoadPreserved p
    status := m.Results fun l s _ t => m.status t = (reference (m.key l s).bytes
      (readConnection (m.read s) (m.key l s).conn)).1
    capacity := m.Results fun _ _ _ t => m.status t ≠ 1
    output := m.Results fun l s _ t => m.initialMemory t = m.expectedMemory l s
    independence := m.Results fun l s _ t => m.initialMemory t = m.expectedMemory l s
    rollback := m.Results fun _ s _ t => m.status t ≠ 0 → m.initialMemory t = m.initialMemory s
    commits := m.Results fun l s _ t => m.status t = 0 ∧ m.initialMemory t = m.expectedMemory l s
    footprint := footprint
    abi := m.Results fun l s _ t => m.returned l s t
    execution := (∀ l s, m.entry l s → ∃ tr t, m.run l s tr t) ∧
      m.Results (fun l s tr _ => tr.length ≤ setupSteps + 12 * (m.key l s).bytes.length / 4)
    trace := m.Pairs Eq
    disclosure := m.Results fun l s _ t => m.status t = 0 ∧ m.initialMemory t = m.expectedMemory l s
    timing := ∀ (cost : Observation → Nat), m.Pairs fun x y => (x.map cost).sum = (y.map cost).sum
    interaction := m.Results fun _ _ tr _ => m.normalEvents tr }

def Machine.Requirements {p} (m : Machine p) : Requirements :=
  m.RequirementsWithFootprint ((m.Results fun l s tr _ => ∀ e ∈ tr, Safe p (m.key l s) e) ∧
    (∀ l s, m.entry l s → Geometry p (m.key l s) ∧ ∃ outside, Borrowed p (m.key l s) outside))

def Machine.AlignedRequirements {p} (m : Machine p)
    (input : m.State → Word × Word) : Baseline.Requirements :=
  m.RequirementsWithFootprint ((m.Results fun l s tr _ => ∀ e ∈ tr, AlignedSafe p (m.key l s) e) ∧
    (∀ l s, m.entry l s → ∃ accessible,
      AlignedGeometry p (m.key l s) (input s).1 (input s).2 accessible ∧
      ∃ outside, AlignedBorrowed p (m.key l s) (input s).1 accessible outside)) 42

end Quic.OnVN
