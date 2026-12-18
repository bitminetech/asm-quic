import Expected.QuicPut24Contract
import Expected.QuicCertSpkiReference

namespace Quic.CertSpki
open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def linkedEntry : Profile → Address
  | .linuxArm => 0x24a670
  | .linuxRV => 0x4e160
  | .linuxX86 => 0x23bba0
  | .macosArm => 0x10000b590
  | .macosX86 => 0x10000ba20
  | .windowsArm => 0x140014b70
  | .windowsX86 => 0x140016270

def linkedCalls : Profile → List Address
  | .linuxArm => [0x24b5a4, 0x24bd00]
  | .linuxRV => [0x4ee0a, 0x4f3d0]
  | .linuxX86 => [0x23cbdb, 0x23d505]
  | .macosArm => [0x10000c4c4, 0x10000cc20]
  | .macosX86 => [0x10000ca5b, 0x10000d385]
  | .windowsArm => [0x140015aa4, 0x140016200]
  | .windowsX86 => [0x1400172ab, 0x140017bd5]

def imageExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 110
  | .linuxArm | .windowsArm | .macosArm => 184
  | .linuxRV => 204

def callReturn {p : Profile} (l : Load p) : Address :=
  l.actualCall + BitVec.ofNat 64 (if p = .linuxRV then 4 else p.callLength)

def address (p : Address) (off : Nat) : Address := p + BitVec.ofNat 64 off

/-- The length and complete bytes of the peer certificate's SubjectPublicKeyInfo
contents are public. Output pre-state and stack contents are excluded. -/
structure Public where
  entry : Address
  span : Address
  countPointer : Address
  output : Address
  stack : Address
  returnPC : Address
  extent : Nat
  bytes : List UInt8
  deriving DecidableEq

def region (base : Address) (size : Nat) : Region := ⟨base, size⟩

structure EntryGeometry (profile : Profile) (p : Public) : Prop where
  spanValid : (region p.span p.extent).Valid
  extentExact : p.bytes.length = p.extent
  spanAligned : p.span.toNat % 8 = 0
  countValid : (region p.countPointer 8).Valid
  outputValid : (region p.output 8).Valid
  stackValid : (region p.stack profile.stack).Valid
  codeValid : (region p.entry (imageExtent profile)).Valid
  countAligned : p.countPointer.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  separatedSpan : (region p.output 8).Disjoint (region p.span p.extent)
  separatedCount : (region p.output 8).Disjoint (region p.countPointer 8)
  separatedStack : (region p.output 8).Disjoint (region p.stack profile.stack)
  separatedImage : (region p.output 8).Disjoint (region p.entry (imageExtent profile))
  separatedReturn : (region p.output 8).Disjoint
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

inductive Route where
  | wrongLength | p256Head | p256Oid | p256Curve | p256Tail | p256 | edHead | edTail | ed
  deriving DecidableEq

def route (bytes : List UInt8) : Route :=
  if bytes.length = 89 then
    if bytes.take 8 ≠ p256Content.take 8 then .p256Head
    else if (bytes.drop 8).take 8 ≠ (p256Content.drop 8).take 8 then .p256Oid
    else if (bytes.drop 16).take 8 ≠ (p256Content.drop 16).take 8 then .p256Curve
    else if (bytes.drop 24).take 1 ≠ p256Content.drop 24 then .p256Tail else .p256
  else if bytes.length = 42 then
    if bytes.take 8 ≠ edContent.take 8 then .edHead
    else if (bytes.drop 8).take 2 ≠ edContent.drop 8 then .edTail else .ed
  else .wrongLength

inductive Location where
  | none | count | oid (index width : Nat) | output | returnWord

def observedAt (p : Public) (site : Nat × Location) : Access :=
  match site.2 with
  | .none => event p.entry site.1
  | .count => readAt p.entry site.1 p.countPointer 8
  | .oid i w => readAt p.entry site.1 (address p.span i) w
  | .output => writeAt p.entry site.1 p.output 8
  | .returnWord => readAt p.entry site.1 p.stack 8

def slice (read : Address → BitVec 8) (p : Address) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (read p).toNat :: slice read (p + 1) n

def Inside (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

def AllowsRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) =>
    Inside (region p.countPointer 8) a w ∨ Inside (region p.span p.extent) a w ∨
    Inside (region p.stack profile.stack) a w

def AllowsWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside (region p.output 8) a w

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

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s t =>
    let p := m.key l s
    m.word t p.output = (reference p.bytes).2 ∧
    (∀ a, ¬ (region p.output 8).Contains a → m.before t a = m.before s a) ∧
    m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s t l' s' t', m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s (m.trace (m.key l s)) t → m.run l' s' (m.trace (m.key l' s')) t' →
    m.word t (m.key l s).output = m.word t' (m.key l' s').output

def TraceFootprint {profile : Profile} (m : Model profile) : Prop :=
  Entries m fun p => ∀ e ∈ m.trace p,
    (region p.entry (imageExtent profile)).Contains e.pc ∧
    AllowsRead profile p e.read ∧ AllowsWrite p e.write

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ load s, m.entry load s → ∃ t, m.run load s (m.trace (m.key load s)) t) ∧
  Entries m fun p => (m.trace p).length ≤ m.bound p.extent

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
    status := Results m fun l s t => m.status t = (reference (m.key l s).bytes).1
    capacity := Results m fun _ _ t => m.status t = 0
    output := Output m
    independence := Independent m
    rollback := Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s
    commits := Results m fun _ _ t => m.status t = 0
    footprint := TraceFootprint m
    abi := Results m m.abi
    execution := Bounded m
    trace := PublicTrace m
    disclosure := Output m
    timing := PublicTiming m
    interaction := Interaction m }

end Quic.CertSpki
