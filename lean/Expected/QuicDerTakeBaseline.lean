import Expected.QuicPut24Contract
import Expected.QuicDerTakeReference

namespace Quic.DerTake
open Quic.Baseline
open Quic.DerNext (byte)
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def linkedEntry : Profile → Address
  | .linuxArm => 0x249df0
  | .linuxRV => 0x4da00
  | .linuxX86 => 0x23b400
  | .macosArm => 0x10000ad10
  | .macosX86 => 0x10000b280
  | .windowsArm => 0x1400142f0
  | .windowsX86 => 0x140015ad0

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24b074, 0x24b0e8, 0x24b170, 0x24b528, 0x24b6e8, 0x24b75c,
      0x24b7d8, 0x24b898, 0x24b9a8, 0x24ba0c, 0x24ba70, 0x24bad4,
      0x24bc20, 0x24bc8c]
  | .linuxRV => [0x4e958, 0x4e9ac, 0x4ea14, 0x4eda4, 0x4ef40, 0x4ef94,
      0x4eff2, 0x4f088, 0x4f150, 0x4f198, 0x4f1e0, 0x4f22a,
      0x4f31e, 0x4f36e]
  | .linuxX86 => [0x23c628, 0x23c6b7, 0x23c76f, 0x23cb4d, 0x23cd22, 0x23cdb0,
      0x23ce50, 0x23cf36, 0x23d08d, 0x23d115, 0x23d19d, 0x23d228,
      0x23d3eb, 0x23d47f]
  | .macosArm => [0x10000bf94, 0x10000c008, 0x10000c090, 0x10000c448, 0x10000c608, 0x10000c67c,
      0x10000c6f8, 0x10000c7b8, 0x10000c8c8, 0x10000c92c, 0x10000c990, 0x10000c9f4,
      0x10000cb40, 0x10000cbac]
  | .macosX86 => [0x10000c4a8, 0x10000c537, 0x10000c5ef, 0x10000c9cd, 0x10000cba2, 0x10000cc30,
      0x10000ccd0, 0x10000cdb6, 0x10000cf0d, 0x10000cf95, 0x10000d01d, 0x10000d0a8,
      0x10000d26b, 0x10000d2ff]
  | .windowsArm => [0x140015574, 0x1400155e8, 0x140015670, 0x140015a28, 0x140015be8, 0x140015c5c,
      0x140015cd8, 0x140015d98, 0x140015ea8, 0x140015f0c, 0x140015f70, 0x140015fd4,
      0x140016120, 0x14001618c]
  | .windowsX86 => [0x140016cf8, 0x140016d87, 0x140016e3f, 0x14001721d, 0x1400173f2, 0x140017480,
      0x140017520, 0x140017606, 0x14001775d, 0x1400177e5, 0x14001786d, 0x1400178f8,
      0x140017abb, 0x140017b4f]

def imageExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 176
  | .linuxRV => 176
  | _ => 180

def callReturn {p : Profile} (l : Load p) : Address :=
  l.actualCall + BitVec.ofNat 64 p.callLength

def address (p : Address) (off : Nat) : Address := p + BitVec.ofNat 64 off

/-- DER content bytes and their extents are public peer-certificate data. -/
structure Public where
  entry : Address
  span : Address
  countPointer : Address
  tagPointer : Address
  expectedTag : UInt64
  output : Address
  stack : Address
  returnPC : Address
  bytes : List UInt8
  deriving DecidableEq

def region (base : Address) (size : Nat) : Region := ⟨base, size⟩

structure EntryGeometry (profile : Profile) (p : Public) : Prop where
  spanValid : (region p.span p.bytes.length).Valid
  tagValid : (region p.tagPointer 8).Valid
  tagAligned : p.tagPointer.toNat % 8 = 0
  separatedTag : (region p.output 24).Disjoint (region p.tagPointer 8)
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
  | emptyHeader | zeroTag | highTag | tagMismatch | badLength
  | short (fits : Bool)
  | missingOne | nonminimalOne | longOne (fits : Bool)
  | missingTwo | leadingZero | longTwo (fits : Bool)
  deriving DecidableEq

def route (bytes : ByteArray) (expectedTag : UInt64) : Route :=
  let tag := (byte bytes 0).toNat
  let first := (byte bytes 1).toNat
  let hi := (byte bytes 2).toNat
  let lo := (byte bytes 3).toNat
  if bytes.size < 2 then .emptyHeader
  else if tag = 0 then .zeroTag
  else if tag % 32 = 31 then .highTag
  else if tag ≠ expectedTag.toNat then .tagMismatch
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
  | none | count | tag | der (index : Nat) | output (index : Nat) | returnWord

def observedAt (p : Public) (site : Nat × Location) : Access :=
  match site.2 with
  | .none => event p.entry site.1
  | .count => readAt p.entry site.1 p.countPointer 8
  | .tag => readAt p.entry site.1 p.tagPointer 8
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
    Inside (region p.tagPointer 8) a w ∨ Inside (region p.countPointer 8) a w ∨ Inside (region p.span p.bytes.length) a w ∨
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

def results (p : Public) := outcome ⟨p.bytes.toArray⟩ p.expectedTag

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

end Quic.DerTake
