import Expected.QuicPut24Contract
import Requirements.QuicDerIntGet

namespace Quic.DerIntGet

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def address (base : Address) (off : Nat) : Address := base + BitVec.ofNat 64 off
def region (base : Address) (size : Nat) : Region := ⟨base, size⟩

def callReturn {p : Profile} (l : Load p) : Address :=
  address l.actualCall p.callLength

def linkedEntry : Profile → Address
  | .linuxX86 => 0x23b7f0
  | .windowsX86 => 0x140015ec0
  | .macosX86 => 0x10000b670
  | .linuxArm => 0x24a220
  | .windowsArm => 0x140014720
  | .macosArm => 0x10000b140
  | .linuxRV => 0x4dd80

def linkedCalls : Profile → List Address
  | .linuxX86 => [0x23b949, 0x23b973]
  | .windowsX86 => [0x140016019, 0x140016043]
  | .macosX86 => [0x10000b7c9, 0x10000b7f3]
  | .linuxArm => [0x24a394, 0x24a3b8]
  | .windowsArm => [0x140014894, 0x1400148b8]
  | .macosArm => [0x10000b2b4, 0x10000b2d8]
  | .linuxRV => [0x4defc, 0x4df20]

def returnWidth (p : Profile) : Nat :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 => 1
  | .linuxRV => 2
  | _ => 4

/-- Caller-supplied accessible extents. A logical bound does not allocate or
map memory. A capacity of zero permits an empty output region. -/
structure Extents where
  input : Nat
  next : Nat
  magnitude : Nat
  deriving DecidableEq

/-- The complete declared DER area comes from the public peer input.
The pre-call output bytes, other registers and spare input room are absent. -/
structure Public where
  entry : Address
  input : Address
  bounds : Address
  next : Address
  magnitude : Address
  stack : Address
  continuation : Address
  count : Nat
  start : Nat
  nextCapacity : Nat
  magnitudeCapacity : Nat
  bytes : List UInt8
  deriving DecidableEq

def Public.inputRegion (p : Public) := region p.input p.count
def Public.boundsRegion (p : Public) := region p.bounds 32
def Public.nextRegion (p : Public) := region p.next p.nextCapacity
def Public.magnitudeRegion (p : Public) := region p.magnitude p.magnitudeCapacity

structure Geometry (profile : Profile) (size : Nat) (p : Public)
    (extents : Extents) : Prop where
  declaredInput : p.count ≤ extents.input
  declaredNext : p.nextCapacity ≤ extents.next
  declaredMagnitude : p.magnitudeCapacity ≤ extents.magnitude
  captured : p.bytes.length = p.count
  inputValid : (region p.input extents.input).Valid
  nextValid : (region p.next extents.next).Valid
  magnitudeValid : (region p.magnitude extents.magnitude).Valid
  boundsValid : p.boundsRegion.Valid
  stackValid : (region p.stack profile.stack).Valid
  codeValid : (region p.entry size).Valid
  returnValid : (region p.continuation (returnWidth profile)).Valid
  alignment : ∀ a ∈ [p.input, p.bounds, p.next, p.magnitude], a.toNat % 8 = 0
  disjoint : ∀ r ∈ [region p.next extents.next, region p.magnitude extents.magnitude],
    ∀ borrowed ∈ [region p.input extents.input, p.boundsRegion, region p.stack profile.stack,
      region p.entry size, region p.continuation (returnWidth profile)], r.Disjoint borrowed
  outputsDisjoint : (region p.next extents.next).Disjoint (region p.magnitude extents.magnitude)
  returnOutside : ¬ (region p.entry size).Contains p.continuation

structure Access where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def event (base : Address) (off : Nat) (read write : Option (Address × Nat) := none) : Access :=
  ⟨address base off, read, write⟩

def readAt (base : Address) (off : Nat) (src : Address) (width : Nat) : Access :=
  event base off (some (src, width)) none

def writeAt (base : Address) (off : Nat) (dst : Address) (width : Nat) : Access :=
  event base off none (some (dst, width))

def slice (read : Address → BitVec 8) (p : Address) (width : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofBitVec (read (address p i))

def Inside (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

def AllowsRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside p.inputRegion a w ∨ Inside p.boundsRegion a w ∨
      Inside (region p.stack profile.stack) a w

def AllowsWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside p.nextRegion a w ∨ Inside p.magnitudeRegion a w

def result (p : Public) : Nat × Option Result :=
  reference p.bytes p.count p.start p.nextCapacity p.magnitudeCapacity

def Published (p : Public) (a : Address) : Prop :=
  match (result p).2 with
  | none => False
  | some v => (region p.next 8).Contains a ∨
      (v.magnitude.isSome ∧ (region p.magnitude 32).Contains a)

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  entry : Load profile → State → Prop
  key : Load profile → State → Public
  run : Load profile → State → List Access → State → Prop
  before : State → Address → BitVec 8
  word : State → Address → BitVec 64
  status : State → BitVec 64
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  ordinary : Address → List Address

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → P l s es t

def Footprint {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s es _ => ∀ e ∈ es,
    (region (m.key l s).entry m.image.length).Contains e.pc ∧
    AllowsRead profile (m.key l s) e.read ∧ AllowsWrite (m.key l s) e.write

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s _ t =>
    let p := m.key l s
    (match (result p).2 with
    | none => True
    | some v => m.word t p.next = BitVec.ofNat 64 v.next ∧
      match v.magnitude with
      | none => True
      | some bytes => slice (m.before t) p.magnitude 32 = bytes ∧
        CanonicalPrefix ((p.bytes.take p.count).drop p.start) bytes (v.next - p.start)) ∧
    (∀ a, ¬ Published p a → m.before t a = m.before s a) ∧ m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t l' s' es' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s es t → m.run l' s' es' t' →
    let p := m.key l s
    match (result p).2 with
    | none => True
    | some v => m.word t p.next = m.word t' p.next ∧
      (v.magnitude.isSome → slice (m.before t) p.magnitude 32 = slice (m.before t') p.magnitude 32)

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
  Results m fun _ _ es _ => es.length ≤ 256

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t l' s' es' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s es t → m.run l' s' es' t' → es = es'

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l s es t l' s' es' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s es t → m.run l' s' es' t' →
    (es.map charge).sum = (es'.map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s es _ =>
    (es.filterMap fun e => if e.pc ∈ m.ordinary (m.key l s).entry
      then none else some ExternalAction.os) = []

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Results m fun l s _ t => (m.status t).toNat = (result (m.key l s)).1
    capacity := Results m fun l s _ t =>
      m.status t = 1 ↔ (m.key l s).nextCapacity < 8 ∨ (m.key l s).magnitudeCapacity < 32
    output := Output m
    independence := Independent m
    rollback := Results m fun _ s _ t => m.status t ≠ 0 → m.before t = m.before s
    commits := Results m fun l s _ t => m.status t = 0 ↔ ((result (m.key l s)).2).isSome
    footprint := Footprint m
    abi := Results m fun l s _ t => m.abi l s t
    execution := Bounded m
    trace := PublicTrace m
    disclosure := Output m
    timing := PublicTiming m
    interaction := Interaction m }

end Quic.DerIntGet
