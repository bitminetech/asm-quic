import Expected.QuicPut24Contract
import Expected.QuicDerTakeReference

namespace Quic.DerTake
open Quic.Baseline
open Quic.DerNext (byte)
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def linkedEntry : Profile → Address
  | .linuxX86 => 0x23a200
  | .windowsX86 => 0x140015ad0
  | .macosX86 => 0x10000b600
  | .linuxArm => 0x24a670
  | .windowsArm => 0x140014310
  | .macosArm => 0x10000b060
  | .linuxRV => 0x504e0

def linkedCalls : Profile → List Address
  | .linuxX86 => [0x23a8cc, 0x23aa09, 0x23aa8e, 0x23abb5, 0x23ac86, 0x23ada6, 0x23ae33, 0x23aeb7, 0x23b3db, 0x23b460, 0x23b50e, 0x23b870, 0x23ba38, 0x23babc, 0x23bb52, 0x23bbef, 0x23bd32, 0x23bdb0, 0x23be2e, 0x23beaf, 0x23c086, 0x23c110]
  | .windowsX86 => [0x14001619c, 0x1400162d9, 0x14001635e, 0x140016485, 0x140016556, 0x140016676, 0x140016703, 0x140016787, 0x140016cab, 0x140016d30, 0x140016dde, 0x140017140, 0x140017308, 0x14001738c, 0x140017422, 0x1400174bf, 0x140017602, 0x140017680, 0x1400176fe, 0x14001777f, 0x140017956, 0x1400179e0]
  | .macosX86 => [0x10000bccc, 0x10000be09, 0x10000be8e, 0x10000bfb5, 0x10000c086, 0x10000c1a6, 0x10000c233, 0x10000c2b7, 0x10000c7db, 0x10000c860, 0x10000c90e, 0x10000cc70, 0x10000ce38, 0x10000cebc, 0x10000cf52, 0x10000cfef, 0x10000d132, 0x10000d1b0, 0x10000d22e, 0x10000d2af, 0x10000d486, 0x10000d510]
  | .linuxArm => [0x24ae54, 0x24af64, 0x24afcc, 0x24b0a0, 0x24b134, 0x24b214, 0x24b280, 0x24b2e0, 0x24b888, 0x24b8f0, 0x24b96c, 0x24bcc0, 0x24be6c, 0x24bed4, 0x24bf44, 0x24bfb8, 0x24c0b4, 0x24c10c, 0x24c164, 0x24c1bc, 0x24c32c, 0x24c38c]
  | .windowsArm => [0x140014af4, 0x140014c04, 0x140014c6c, 0x140014d40, 0x140014dd4, 0x140014eb4, 0x140014f20, 0x140014f80, 0x140015528, 0x140015590, 0x14001560c, 0x140015960, 0x140015b0c, 0x140015b74, 0x140015be4, 0x140015c58, 0x140015d54, 0x140015dac, 0x140015e04, 0x140015e5c, 0x140015fcc, 0x14001602c]
  | .macosArm => [0x10000b844, 0x10000b954, 0x10000b9bc, 0x10000ba90, 0x10000bb24, 0x10000bc04, 0x10000bc70, 0x10000bcd0, 0x10000c278, 0x10000c2e0, 0x10000c35c, 0x10000c6b0, 0x10000c85c, 0x10000c8c4, 0x10000c934, 0x10000c9a8, 0x10000caa4, 0x10000cafc, 0x10000cb54, 0x10000cbac, 0x10000cd1c, 0x10000cd7c]
  | .linuxRV => [0x50b2c, 0x50bfc, 0x50c48, 0x50ce4, 0x50d50, 0x50e5a, 0x50eaa, 0x50ef2, 0x51362, 0x513b0, 0x51412, 0x51746, 0x518da, 0x51928, 0x51980, 0x519d8, 0x51a94, 0x51ad6, 0x51b18, 0x51b5c, 0x51c6e, 0x51cb8]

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
  Entries m fun p => ∀ e ∈ m.trace p,
    (region p.entry (imageExtent profile)).Contains e.pc ∧
    AllowsRead profile p e.read ∧ AllowsWrite p e.write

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
