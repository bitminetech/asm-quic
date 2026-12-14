import Expected.QuicPut24Contract
import Expected.QuicDerTakeReference

namespace Quic.DerTake
open Quic.Baseline
open Quic.DerNext (byte)
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def linkedEntry : Profile → Address
  | .linuxArm => 0x24a190
  | .linuxRV => 0x4fe60
  | .linuxX86 => 0x239c80
  | .macosArm => 0x10000b040
  | .macosX86 => 0x10000b600
  | .windowsArm => 0x1400142f0
  | .windowsX86 => 0x140015ad0

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24aa60, 0x24aad4, 0x24abb4, 0x24ac54, 0x24ad40, 0x24adb8,
      0x24ae24, 0x24b434, 0x24b4a8, 0x24b530, 0x24b8f8, 0x24baa8,
      0x24bb1c, 0x24bb98, 0x24bc58, 0x24bd68, 0x24bdcc, 0x24be30,
      0x24be94, 0x24c020, 0x24c08c]
  | .linuxRV => [0x50602, 0x50654, 0x506f8, 0x5076a, 0x50880, 0x508d6,
      0x50924, 0x50df8, 0x50e4c, 0x50eb4, 0x51254, 0x513e0,
      0x51434, 0x51492, 0x51528, 0x515f0, 0x51638, 0x51680,
      0x516ca, 0x517ee, 0x5183e]
  | .linuxX86 => [0x23a473, 0x23a502, 0x23a633, 0x23a70e, 0x23a830, 0x23a8c7,
      0x23a955, 0x23aee8, 0x23af77, 0x23b02f, 0x23b423, 0x23b5f2,
      0x23b680, 0x23b720, 0x23b806, 0x23b95d, 0x23b9e5, 0x23ba6d,
      0x23baf8, 0x23bced, 0x23bd81]
  | .macosArm => [0x10000b910, 0x10000b984, 0x10000ba64, 0x10000bb04, 0x10000bbf0, 0x10000bc68,
      0x10000bcd4, 0x10000c2e4, 0x10000c358, 0x10000c3e0, 0x10000c7a8, 0x10000c958,
      0x10000c9cc, 0x10000ca48, 0x10000cb08, 0x10000cc18, 0x10000cc7c, 0x10000cce0,
      0x10000cd44, 0x10000ced0, 0x10000cf3c]
  | .macosX86 => [0x10000bdf3, 0x10000be82, 0x10000bfb3, 0x10000c08e, 0x10000c1b0, 0x10000c247,
      0x10000c2d5, 0x10000c868, 0x10000c8f7, 0x10000c9af, 0x10000cda3, 0x10000cf72,
      0x10000d000, 0x10000d0a0, 0x10000d186, 0x10000d2dd, 0x10000d365, 0x10000d3ed,
      0x10000d478, 0x10000d66d, 0x10000d701]
  | .windowsArm => [0x140014bc0, 0x140014c34, 0x140014d14, 0x140014db4, 0x140014ea0, 0x140014f18,
      0x140014f84, 0x140015594, 0x140015608, 0x140015690, 0x140015a58, 0x140015c08,
      0x140015c7c, 0x140015cf8, 0x140015db8, 0x140015ec8, 0x140015f2c, 0x140015f90,
      0x140015ff4, 0x140016180, 0x1400161ec]
  | .windowsX86 => [0x1400162c3, 0x140016352, 0x140016483, 0x14001655e, 0x140016680, 0x140016717,
      0x1400167a5, 0x140016d38, 0x140016dc7, 0x140016e7f, 0x140017273, 0x140017442,
      0x1400174d0, 0x140017570, 0x140017656, 0x1400177ad, 0x140017835, 0x1400178bd,
      0x140017948, 0x140017b3d, 0x140017bd1]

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
