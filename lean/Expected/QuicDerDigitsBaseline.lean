import Expected.QuicPut24Contract
import Expected.QuicDerDigitsReference

namespace Quic.DerDigits
open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction)

def linkedEntry : Profile → Address
  | .linuxX86 => 0x23b4f0
  | .windowsX86 => 0x140015bc0
  | .macosX86 => 0x10000b370
  | .linuxArm => 0x249ee0
  | .windowsArm => 0x1400143e0
  | .macosArm => 0x10000ae00
  | .linuxRV => 0x4daf0

def linkedCalls : Profile → List Address
  | .linuxX86 => [0x23b586, 0x23b5da, 0x23b629, 0x23b668, 0x23b6a7, 0x23b6ea, 0x23b72a]
  | .windowsX86 => [0x140015c56, 0x140015caa, 0x140015cf9, 0x140015d38, 0x140015d77, 0x140015dba, 0x140015dfa]
  | .macosX86 => [0x10000b406, 0x10000b45a, 0x10000b4a9, 0x10000b4e8, 0x10000b527, 0x10000b56a, 0x10000b5aa]
  | .linuxArm => [0x249f9c, 0x249ff4, 0x24a040, 0x24a080, 0x24a0c0, 0x24a100, 0x24a140]
  | .windowsArm => [0x14001449c, 0x1400144f4, 0x140014540, 0x140014580, 0x1400145c0, 0x140014600, 0x140014640]
  | .macosArm => [0x10000aebc, 0x10000af14, 0x10000af60, 0x10000afa0, 0x10000afe0, 0x10000b020, 0x10000b060]
  | .linuxRV => [0x4db88, 0x4dbc8, 0x4dc02, 0x4dc32, 0x4dc62, 0x4dc96, 0x4dccc]

def imageExtent : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 54
  | .linuxArm | .windowsArm | .macosArm => 60
  | .linuxRV => 44

def callReturn {p : Profile} (l : Load p) : Address :=
  l.actualCall + BitVec.ofNat 64 (if p = .linuxRV then 4 else p.callLength)

def address (p : Address) (off : Nat) : Address := p + BitVec.ofNat 64 off

/-- DER time fields and their extents are public peer-certificate data. -/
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
  outputValid : (region p.output 8).Valid
  stackValid : (region p.stack profile.stack).Valid
  codeValid : (region p.entry (imageExtent profile)).Valid
  spanAligned : p.span.toNat % 8 = 0
  countAligned : p.countPointer.toNat % 8 = 0
  outputAligned : p.output.toNat % 8 = 0
  separatedSpan : (region p.output 8).Disjoint (region p.span p.bytes.length)
  separatedCount : (region p.output 8).Disjoint (region p.countPointer 8)
  separatedStack : (region p.output 8).Disjoint (region p.stack profile.stack)
  separatedImage : (region p.output 8).Disjoint (region p.entry (imageExtent profile))
  separatedReturn : (region p.output 8).Disjoint
    (region p.returnPC (if profile.stack = 8 then 1 else 4))

/-- Caller-supplied extent and grants for the complete readable span.
The count bounds the reads within this existing borrow. -/
def SpanBorrow (p : Public) (readable : Address → Prop) : Prop :=
  ∃ accessible : Nat, p.bytes.length ≤ accessible ∧
    (region p.span accessible).Valid ∧
    (region p.output 8).Disjoint (region p.span accessible) ∧
    ∀ j < accessible, readable (address p.span j)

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

end Quic.DerDigits
