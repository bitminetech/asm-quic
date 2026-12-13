import Reference.QuicCidPut
import Reference.QuicCopy
import Expected.QuicPut24Contract

namespace Quic.CidPut.Contract

open Quic.Baseline
open Quic.Copy (address ByteMemory)
open Quic.Put24.Contract (Profile Load LoadPreserved ExternalAction Timing)

def imageSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 33
  | .linuxArm | .windowsArm | .macosArm => 52
  | .linuxRV => 40

def continuation {p : Profile} (load : Load p) : Address :=
  load.actualCall + BitVec.ofNat 64 p.callLength

structure Public where
  entry : Address
  dst : Address
  src : Address
  countPointer : Address
  stack : Address
  returnPC : Address
  count : Nat
  deriving DecidableEq

def region (base : Address) (bytes : Nat) : Region := ⟨base, bytes⟩

def InsideAccess (r : Region) (p : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ p.toNat ∧ p.toNat + width ≤ r.base.toNat + r.size

structure EntryGeometry (profile : Profile) (p : Public) : Prop where
  srcValid : (region p.src p.count).Valid
  dstValid : (region p.dst 32).Valid
  countValid : (region p.countPointer 8).Valid
  stackValid : (region p.stack profile.stack).Valid
  codeValid : (region p.entry (imageSize profile + if profile = .linuxRV then 2 else 0)).Valid
  countBound : p.count ≤ wireLimit
  srcAligned : p.src.toNat % 8 = 0
  dstAligned : p.dst.toNat % 8 = 0
  countAligned : p.countPointer.toNat % 8 = 0
  separatedSource : (region p.dst 32).Disjoint (region p.src p.count)
  separatedCount : (region p.dst 32).Disjoint (region p.countPointer 8)
  separatedStack : (region p.dst 32).Disjoint (region p.stack profile.stack)
  separatedImage : (region p.dst 32).Disjoint
    (region p.entry (imageSize profile + if profile = .linuxRV then 2 else 0))

structure Access where
  pc : Address
  width : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def AllowsRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => InsideAccess (region p.src p.count) a w ∨
      InsideAccess (region p.countPointer 8) a w ∨ InsideAccess (region p.stack profile.stack) a w

def AllowsWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => InsideAccess (region p.dst 32) a w

def InternalActions (ordinary : List Address) (trace : List Access) : List ExternalAction :=
  trace.filterMap fun e => if e.pc ∈ ordinary then none else some .os

/-- The target deployment supplies ordinary RAM, loader identity and the
exclusive write loan. Trace costs range over every function of the public
architectural observations and fixed public machine history. -/
structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  image : List UInt8
  entry : Load profile → Initial → Prop
  key : Load profile → Initial → Public
  run : Load profile → Initial → List Access → Final → Prop
  trace : Public → List Access
  before : Initial → ByteMemory
  after : Final → ByteMemory
  status : Final → Address
  abi : Load profile → Initial → Final → Prop
  frame : Load profile → Initial → Final → Prop
  bound : Nat → Nat
  ordinary : Address → List Address

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.Initial → m.Final → Prop) : Prop :=
  ∀ load s t, m.entry load s → m.run load s (m.trace (m.key load s)) t → P load s t

def RecordResult {profile : Profile} (m : Model profile) : Prop :=
  Results m fun load s t =>
    let p := m.key load s
    ∃ bounded : p.count ≤ wireLimit,
      let source : ConnectionId :=
        ⟨p.count, bounded, Quic.Copy.snapshot (m.before s) p.src p.count⟩
      (∀ i : Fin 32, m.after t (address p.dst i.val) = ((reference source).2[i]).toBitVec) ∧
      ∀ a, ¬ (region p.dst 32).Contains a → m.after t a = m.before s a

def Returned {profile : Profile} (m : Model profile) : Prop :=
  Results m fun load s t => m.abi load s t ∧ m.frame load s t

def Entries {profile : Profile} (m : Model profile) (P : Public → Prop) : Prop :=
  ∀ load s, m.entry load s → P (m.key load s)

def TraceFootprint {profile : Profile} (m : Model profile) : Prop :=
  Entries m fun p => ∀ e ∈ m.trace p,
    InsideAccess (region p.entry (imageSize profile)) e.pc e.width ∧
      AllowsRead profile p e.read ∧ AllowsWrite p e.write

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ load s, m.entry load s → ∃ t, m.run load s (m.trace (m.key load s)) t) ∧
  Entries m fun p => (m.trace p).length ≤ m.bound p.count

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ load s other t, m.entry load s → m.entry other t → m.key load s = m.key other t →
    m.trace (m.key load s) = m.trace (m.key other t)

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) load s other t, m.entry load s → m.entry other t →
    m.key load s = m.key other t →
    ((m.trace (m.key load s)).map charge).sum = ((m.trace (m.key other t)).map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  Entries m fun p => InternalActions (m.ordinary p.entry) (m.trace p) = []

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Results m fun _ _ t => m.status t = 0
    capacity := Results m fun _ _ t => m.status t = 0
    output := RecordResult m
    independence := RecordResult m
    rollback := Results m fun _ s t => m.status t ≠ 0 → m.after t = m.before s
    commits := Results m fun _ s t => m.status t ≠ 0 → m.after t = m.before s
    footprint := TraceFootprint m
    abi := Returned m
    execution := Bounded m
    trace := PublicTrace m
    disclosure := RecordResult m
    timing := PublicTiming m
    interaction := Interaction m }

end Quic.CidPut.Contract
