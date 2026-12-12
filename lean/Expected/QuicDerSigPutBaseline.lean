import Expected.QuicDerIntPutBaseline
import Reference.QuicDerSigPut

namespace Quic.DerSigPut

open Quic.Baseline
open Quic.DerIntPut (Access address region slice Inside)
open Quic.Put24.Contract (Load LoadPreserved Profile ExternalAction)

def stackBytes : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 64
  | _ => 48

def entryReturnBytes : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 8
  | _ => 0

structure ScalarControl where
  skip : Nat
  pad : Bool
  deriving DecidableEq

def scalarControl (value : List UInt8) : ScalarControl :=
  ⟨Quic.DerIntPut.skipped value, Quic.DerIntPut.padded value⟩

def ScalarControl.bytes (c : ScalarControl) : Nat :=
  2 + (32 - c.skip) + if c.pad then 1 else 0

/-- The discarded-zero counts and sign padding are observable signature
metadata. Prior memory and the remaining scalar bytes are absent. -/
structure Public where
  entry : Address
  integerEntry : Address
  src : Address
  dst : Address
  written : Address
  sp : Address
  returnPC : Address
  r : ScalarControl
  s : ScalarControl
  deriving DecidableEq

def Public.stackBase (p : Public) (profile : Profile) : Address :=
  p.sp - BitVec.ofNat 64 (stackBytes profile)

def Public.stack (p : Public) (profile : Profile) : Region :=
  region (p.stackBase profile) (stackBytes profile + entryReturnBytes profile)

def Public.stackWritable (p : Public) (profile : Profile) : Region :=
  region (p.stackBase profile) (stackBytes profile)

def Public.source (p : Public) : Region := region p.src 64
def Public.destination (p : Public) : Region := region p.dst 72
def Public.writtenWord (p : Public) : Region := region p.written 8

structure Geometry (profile : Profile) (p : Public) (wrapperSize : Nat) : Prop where
  stackNonWrapping : stackBytes profile ≤ p.sp.toNat
  valuesValid : p.source.Valid ∧ p.destination.Valid ∧ p.writtenWord.Valid
  valuesAligned : p.src.toNat % 8 = 0 ∧ p.dst.toNat % 8 = 0 ∧ p.written.toNat % 8 = 0
  stackValid : (p.stack profile).Valid
  codeValid : (region p.entry wrapperSize).Valid ∧
    (region p.integerEntry (Quic.DerIntPut.imageExtent profile)).Valid ∧
    (region p.returnPC (Quic.DerIntPut.returnWidth profile)).Valid
  privateWritable : ∀ r ∈ [p.destination, p.writtenWord, p.stack profile],
    ∀ other ∈ [p.source, region p.entry wrapperSize,
      region p.integerEntry (Quic.DerIntPut.imageExtent profile),
      region p.returnPC (Quic.DerIntPut.returnWidth profile)], r.Disjoint other
  outputDisjoint : p.destination.Disjoint p.writtenWord ∧
    p.destination.Disjoint (p.stack profile) ∧ p.writtenWord.Disjoint (p.stack profile)
  returnOutside : ¬ (region p.entry wrapperSize).Contains p.returnPC ∧
    ¬ (region p.integerEntry (Quic.DerIntPut.imageExtent profile)).Contains p.returnPC
  wrapperInteger : (region p.entry wrapperSize).Disjoint
    (region p.integerEntry (Quic.DerIntPut.imageExtent profile))

def AllowedRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) => Inside p.source a w ∨ Inside (p.stack profile) a w

def AllowedWrite (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, w) =>
    Inside p.destination a w ∨ Inside p.writtenWord a w ∨ Inside (p.stackWritable profile) a w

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
  exactTrace : Public → List Access
  mappedCalls : Load profile → State → List Access → State → Prop
  ordinary : Public → List Address

def Model.input {profile : Profile} (m : Model profile) (l : Load profile) (s : m.State) :=
  slice (m.before s) (m.key l s).src 64

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → m.State → Prop) : Prop :=
  ∀ load s t es, m.entry load s → m.run load s es t → P load s t

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s t =>
    let p := m.key l s
    let encoded := reference (m.input l s)
    8 ≤ encoded.length ∧ encoded.length ≤ 72 ∧
    m.word t p.written = BitVec.ofNat 64 encoded.length ∧
    slice (m.before t) p.dst encoded.length = encoded ∧
    (∀ a, ¬ (region p.dst encoded.length).Contains a → ¬ p.writtenWord.Contains a →
      ¬ (p.stackWritable profile).Contains a → m.before t a = m.before s a) ∧ m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s t l' s' t' es es', m.entry l s → m.entry l' s' →
    m.input l s = m.input l' s' → m.run l s es t → m.run l' s' es' t' →
    let p := m.key l s
    let p' := m.key l' s'
    let n := (reference (m.input l s)).length
    m.word t p.written = m.word t' p'.written ∧
    slice (m.before t) p.dst n = slice (m.before t') p'.dst n

def TraceFootprint {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → ∀ e ∈ es,
    let p := m.key l s
    ((region p.entry m.image.length).Contains e.pc ∨
      (region p.integerEntry (Quic.DerIntPut.imageExtent profile)).Contains e.pc) ∧
    AllowedRead profile p e.read ∧ AllowedWrite profile p e.write

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
  ∀ l s es t, m.entry l s → m.run l s es t → es.length ≤ 576

def TraceCorrect {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → es = m.exactTrace (m.key l s)

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s t l' s' t' es es', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s es t → m.run l' s' es' t' → es = es'

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l s t l' s' t' es es',
    m.entry l s → m.entry l' s' → m.key l s = m.key l' s' →
    m.run l s es t → m.run l' s' es' t' → (es.map charge).sum = (es'.map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t →
    (es.filterMap fun e => if e.pc ∈ m.ordinary (m.key l s)
      then none else some ExternalAction.os) = []

def CallPreconditions {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → m.mappedCalls l s es t

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := m.image
      loading := LoadPreserved profile
      status := Results m fun _ _ t => m.status t = 0
      capacity := Results m fun _ _ t => m.status t ≠ 1
      output := Output m
      independence := Independent m
      rollback := Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s
      commits := Results m fun _ _ t => m.status t = 0
      footprint := TraceFootprint m
      abi := Results m m.abi
      execution := Bounded m
      trace := TraceCorrect m ∧ PublicTrace m
      disclosure := Output m
      timing := PublicTiming m
      interaction := Interaction m } with
    calleePreconditions := CallPreconditions m
    integrationClaims := CallPreconditions m ∧ Interaction m }

end Quic.DerSigPut
