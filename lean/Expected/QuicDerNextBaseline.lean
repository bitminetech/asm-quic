import Expected.QuicPut24Contract
import Expected.QuicDerNextReference

namespace Quic.DerNext
open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def linkedEntry : Profile → Address
  | .linuxArm => 0x249d40
  | .linuxRV => 0x4d950
  | .linuxX86 => 0x23b350
  | .macosArm => 0x10000ac60
  | .macosX86 => 0x10000b1d0
  | .windowsArm => 0x140014240
  | .windowsX86 => 0x140015a20

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24a990, 0x24a9d8, 0x24aa14, 0x24aae0, 0x24ab34, 0x24b928,
      0x24bb30, 0x24bb98, 0x24bd5c]
  | .linuxRV => [0x4e3f4, 0x4e426, 0x4e452, 0x4e4ee, 0x4e52e, 0x4f0f4,
      0x4f26e, 0x4f2bc, 0x4f418]
  | .linuxX86 => [0x23bfad, 0x23c00c, 0x23c05c, 0x23c14c, 0x23c1b9, 0x23cfeb,
      0x23d2a7, 0x23d337, 0x23d581]
  | .macosArm => [0x10000b8b0, 0x10000b8f8, 0x10000b934, 0x10000ba00, 0x10000ba54, 0x10000c848,
      0x10000ca50, 0x10000cab8, 0x10000cc7c]
  | .macosX86 => [0x10000be2d, 0x10000be8c, 0x10000bedc, 0x10000bfcc, 0x10000c039, 0x10000ce6b,
      0x10000d127, 0x10000d1b7, 0x10000d401]
  | .windowsArm => [0x140014e90, 0x140014ed8, 0x140014f14, 0x140014fe0, 0x140015034, 0x140015e28,
      0x140016030, 0x140016098, 0x14001625c]
  | .windowsX86 => [0x14001667d, 0x1400166dc, 0x14001672c, 0x14001681c, 0x140016889, 0x1400176bb,
      0x140017977, 0x140017a07, 0x140017c51]

def imageExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 165
  | _ => 160

def callReturn {p : Profile} (l : Load p) : Address :=
  l.actualCall + BitVec.ofNat 64 p.callLength

def address (p : Address) (off : Nat) : Address := p + BitVec.ofNat 64 off

/-- DER content bytes and their extents are public peer-certificate data. -/
structure Public where
  entry : Address
  span : Address
  countPointer : Address
  output : Address
  stack : Address
  returnPC : Address
  bytes : List UInt8
  deriving DecidableEq

def region (base : Address) (size : Nat) : Region := ⟨base, size⟩

structure EntryGeometry (profile : Profile) (p : Public) : Prop where
  spanValid : (region p.span p.bytes.length).Valid
  countValid : (region p.countPointer 8).Valid
  outputValid : (region p.output 24).Valid
  stackValid : (region p.stack profile.stack).Valid
  codeValid : (region p.entry (imageExtent profile)).Valid
  countAligned : p.countPointer.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  separatedSpan : (region p.output 24).Disjoint (region p.span p.bytes.length)
  separatedCount : (region p.output 24).Disjoint (region p.countPointer 8)
  separatedStack : (region p.output 24).Disjoint (region p.stack profile.stack)
  separatedImage : (region p.output 24).Disjoint (region p.entry (imageExtent profile))
  separatedReturn : (region p.output 24).Disjoint
    (region p.returnPC (if profile.stack = 8 then 1 else 4))

structure Access where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def event (base : Address) (offset : Nat) (read write : Option (Address × Nat) := none) :
    Access := ⟨address base offset, read, write⟩

def sites (base : Address) (offsets : List Nat) : List Access :=
  offsets.map (fun off => event base off)

def readAt (base : Address) (offset : Nat) (p : Address) (size : Nat) : Access :=
  event base offset (some (p, size)) none

def writeAt (base : Address) (offset : Nat) (p : Address) (size : Nat) : Access :=
  event base offset none (some (p, size))

/-- The terminal branch partitions the traces by the validated header fields. -/
inductive Route where
  | emptyHeader | zeroTag | highTag | badLength
  | short (fits : Bool)
  | missingOne | nonminimalOne | longOne (fits : Bool)
  | missingTwo | leadingZero | longTwo (fits : Bool)
  deriving DecidableEq

def route (bytes : ByteArray) : Route :=
  let tag := (byte bytes 0).toNat
  let first := (byte bytes 1).toNat
  let hi := (byte bytes 2).toNat
  let lo := (byte bytes 3).toNat
  if bytes.size < 2 then .emptyHeader
  else if tag = 0 then .zeroTag
  else if tag % 32 = 31 then .highTag
  else if first < 128 then .short (2 + first ≤ bytes.size)
  else if first = 129 then
    if bytes.size < 3 then .missingOne
    else if hi < 128 then .nonminimalOne
    else .longOne (3 + hi ≤ bytes.size)
  else if first = 130 then
    if bytes.size < 4 then .missingTwo
    else if hi = 0 then .leadingZero
    else .longTwo (4 + (256 * hi + lo) ≤ bytes.size)
  else .badLength

inductive Location where
  | none | count | der (index : Nat) | output (index : Nat) | returnWord

def observedAt (p : Public) (site : Nat × Location) : Access :=
  match site.2 with
  | .none => event p.entry site.1
  | .count => readAt p.entry site.1 p.countPointer 8
  | .der i => readAt p.entry site.1 (address p.span i) 1
  | .output i => writeAt p.entry site.1 (address p.output (8 * i)) 8
  | .returnWord => readAt p.entry site.1 p.stack 8

def slice (read : Address → BitVec 8) (p : Address) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (read p).toNat :: slice read (p + 1) n

def Inside (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

def AllowsRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) =>
    Inside (region p.countPointer 8) a w ∨ Inside (region p.span p.bytes.length) a w ∨
    Inside (region p.stack profile.stack) a w

def AllowsWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside (region p.output 24) a w

def Safe (profile : Profile) (p : Public) (e : Access) : Prop :=
  (region p.entry (imageExtent profile)).Contains e.pc ∧
    AllowsRead profile p e.read ∧ AllowsWrite p e.write

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  entry : Load profile → State → Prop
  key : Load profile → State → Public
  run : Load profile → State → List Access → State → Prop
  trace : Public → List Access
  before : State → Address → BitVec 8
  word : State → Address → BitVec 64
  status : State → BitVec 64
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  bound : Nat → Nat
  ordinary : Address → List Address
  safe : Public → Access → Prop

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → m.State → Prop) : Prop :=
  ∀ load s t, m.entry load s → m.run load s (m.trace (m.key load s)) t → P load s t

def Entries {profile : Profile} (m : Model profile) (P : Public → Prop) : Prop :=
  ∀ load s, m.entry load s → P (m.key load s)

def results (p : Public) := outcome ⟨p.bytes.toArray⟩

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s t =>
    let p := m.key l s
    (match (results p).2 with
      | some (tag, start, stop) => m.word t p.output = tag ∧
          m.word t (address p.output 8) = start ∧ m.word t (address p.output 16) = stop
      | none => m.before t = m.before s) ∧
    (∀ a, ¬ (region p.output 24).Contains a → m.before t a = m.before s a) ∧
    m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s t l' s' t', m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s (m.trace (m.key l s)) t → m.run l' s' (m.trace (m.key l' s')) t' →
    ∀ (v : BitVec 64 × BitVec 64 × BitVec 64), (results (m.key l s)).2 = some v →
      ∀ j < 3, m.word t (address (m.key l s).output (8 * j)) =
        m.word t' (address (m.key l' s').output (8 * j))

def TraceFootprint {profile : Profile} (m : Model profile) : Prop :=
  Entries m fun p => ∀ e ∈ m.trace p, m.safe p e

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ load s, m.entry load s → ∃ t, m.run load s (m.trace (m.key load s)) t) ∧
  Entries m fun p => (m.trace p).length ≤ m.bound p.bytes.length

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s t l' s' t' trace trace', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s trace t → m.run l' s' trace' t' →
    trace = trace'

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l s t l' s' t' trace trace',
    m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s trace t → m.run l' s' trace' t' →
    (trace.map charge).sum = (trace'.map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  Entries m fun p =>
    ((m.trace p).filterMap fun e => if e.pc ∈ m.ordinary p.entry then none else some ExternalAction.os) = []

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Results m fun l s t => m.status t = (results (m.key l s)).1
    capacity := Results m fun _ _ t => m.status t ≠ 1
    output := Output m
    independence := Independent m
    rollback := Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s
    commits := Results m fun l s t => m.status t = 0 ↔ ((results (m.key l s)).2).isSome
    footprint := TraceFootprint m
    abi := Results m m.abi
    execution := Bounded m
    trace := PublicTrace m
    disclosure := Output m
    timing := PublicTiming m
    interaction := Interaction m }

end Quic.DerNext
