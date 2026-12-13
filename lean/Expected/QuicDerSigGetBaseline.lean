import Expected.QuicDerSigGetLinked
import Reference.QuicDerSigGet

namespace Quic.DerSigGet

open Quic.Baseline
open Quic.DerIntGet (Access address region slice Inside)
open Quic.Put24.Contract (Load LoadPreserved Profile ExternalAction)

structure Extents where
  input : Nat
  found : Nat
  signature : Nat
  deriving DecidableEq

/-- The DER signature is public peer input. Output entry values, spare
input bytes and unrelated registers are outside the public projection. -/
structure Public where
  entry : Address
  integerEntry : Address
  input : Address
  bounds : Address
  found : Address
  signature : Address
  sp : Address
  continuation : Address
  count : Nat
  foundCapacity : Nat
  signatureCapacity : Nat
  bytes : List UInt8
  deriving DecidableEq

def Public.stackWritable (p : Public) : Region := region (p.sp - 80) 80
def Public.stack (profile : Profile) (p : Public) : Region :=
  region (p.sp - 80) (80 + profile.stack)

def Public.inputRegion (p : Public) : Region := region p.input p.count
def Public.boundsRegion (p : Public) : Region := region p.bounds 24
def Public.foundRegion (p : Public) : Region := region p.found p.foundCapacity
def Public.signatureRegion (p : Public) : Region := region p.signature p.signatureCapacity

structure Geometry (profile : Profile) (wrapperSize integerSize : Nat)
    (p : Public) (extents : Extents) : Prop where
  declared : p.count ≤ extents.input ∧ p.foundCapacity ≤ extents.found ∧
    p.signatureCapacity ≤ extents.signature
  captured : p.bytes.length = p.count
  valid : ∀ r ∈ [region p.input extents.input, p.boundsRegion,
      region p.found extents.found, region p.signature extents.signature,
      p.stack profile, region p.entry wrapperSize, region p.integerEntry integerSize,
      region p.continuation (Quic.DerIntGet.returnWidth profile)], r.Valid
  stackNonWrapping : 80 ≤ p.sp.toNat
  aligned : ∀ a ∈ [p.input, p.bounds, p.found, p.signature], a.toNat % 8 = 0
  exclusive : ∀ r ∈ [region p.found extents.found, region p.signature extents.signature, p.stack profile],
    ∀ b ∈ [region p.input extents.input, p.boundsRegion, region p.entry wrapperSize,
      region p.integerEntry integerSize, region p.continuation (Quic.DerIntGet.returnWidth profile)],
      r.Disjoint b
  writableDisjoint : (region p.found extents.found).Disjoint (region p.signature extents.signature) ∧
    (region p.found extents.found).Disjoint (p.stack profile) ∧
    (region p.signature extents.signature).Disjoint (p.stack profile)
  separateCode : (region p.entry wrapperSize).Disjoint (region p.integerEntry integerSize)
  returnOutside : ¬(region p.entry wrapperSize).Contains p.continuation ∧
    ¬(region p.integerEntry integerSize).Contains p.continuation

def result (p : Public) : Nat × Option Outcome :=
  reference p.bytes p.count p.foundCapacity p.signatureCapacity

def Published (p : Public) (a : Address) : Prop :=
  match (result p).2 with
  | none => False
  | some v => (region p.found 8).Contains a ∨
      (v.r.isSome ∧ (region p.signature 32).Contains a) ∨
      (v.s.isSome ∧ (region (address p.signature 32) 32).Contains a)

def AllowedRead (profile : Profile) (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, n) => Inside p.inputRegion a n ∨ Inside p.boundsRegion a n ∨ Inside (p.stack profile) a n

def AllowedWrite (p : Public) : Option (Address × Nat) → Prop
  | none => True
  | some (a, n) => Inside p.foundRegion a n ∨ Inside p.signatureRegion a n ∨ Inside p.stackWritable a n

structure Model (profile : Profile) where
  State : Type
  image : List UInt8
  integerImage : List UInt8
  entry : Load profile → State → Prop
  key : Load profile → State → Public
  run : Load profile → State → List Access → State → Prop
  byte : State → Address → BitVec 8
  word : State → Address → BitVec 64
  status : State → BitVec 64
  abi : Load profile → State → State → Prop
  permissions : State → State → Prop
  mappedCalls : Load profile → State → List Access → State → Prop
  ordinary : Public → List Address

def Results {profile : Profile} (m : Model profile)
    (P : Load profile → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → P l s es t

def Publications {profile : Profile} (m : Model profile) (t : m.State) (p : Public) :
    List (Address × List UInt8) :=
  let outcome := (result p).2
  (outcome.toList.flatMap fun v =>
    let word := slice (m.byte t) p.found 8
    [(p.found, word)] ++
      (v.r.toList.map fun _ => (p.signature, slice (m.byte t) p.signature 32)) ++
      (v.s.toList.map fun _ => (address p.signature 32, slice (m.byte t) (address p.signature 32) 32)))

def Output {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s _ t =>
    let p := m.key l s
    (∀ v, (result p).2 = some v →
      m.word t p.found = (if v.found then 1 else 0) ∧
      (∀ r, v.r = some r → slice (m.byte t) p.signature 32 = r) ∧
      (∀ s, v.s = some s → slice (m.byte t) (address p.signature 32) 32 = s)) ∧
    (∀ a, ¬ Published p a → ¬ p.stackWritable.Contains a → m.byte t a = m.byte s a) ∧
    m.permissions s t

def Independent {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t l' s' es' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s es t → m.run l' s' es' t' →
    Publications m t (m.key l s) = Publications m t' (m.key l' s')

def Footprint {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s es _ => ∀ e ∈ es,
    let p := m.key l s
    ((region p.entry m.image.length).Contains e.pc ∨
      (region p.integerEntry m.integerImage.length).Contains e.pc) ∧
    AllowedRead profile p e.read ∧ AllowedWrite p e.write

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
  Results m fun _ _ es _ => es.length ≤ 576

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ l s es t l' s' es' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s es t → m.run l' s' es' t' → es = es'

def PublicTiming {profile : Profile} (m : Model profile) : Prop :=
  ∀ (charge : Access → Nat) l s es t l' s' es' t', m.entry l s → m.entry l' s' →
    m.key l s = m.key l' s' → m.run l s es t → m.run l' s' es' t' →
    (es.map charge).sum = (es'.map charge).sum

def Interaction {profile : Profile} (m : Model profile) : Prop :=
  Results m fun l s es _ =>
    (es.filterMap fun e => if e.pc ∈ m.ordinary (m.key l s) then none
      else some ExternalAction.os) = []

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := m.image
      loading := LoadPreserved profile
      status := Results m fun l s _ t => (m.status t).toNat = (result (m.key l s)).1
      capacity := Results m fun l s _ t =>
        m.status t = 1 ↔ (m.key l s).foundCapacity < 8 ∨ (m.key l s).signatureCapacity < 64
      output := Output m
      independence := Independent m
      rollback := Results m fun l s _ t => m.status t ≠ 0 →
        ∀ a, ¬(m.key l s).stackWritable.Contains a → m.byte t a = m.byte s a
      commits := Results m fun l s _ t => m.status t = 0 ↔ ((result (m.key l s)).2).isSome
      footprint := Footprint m
      abi := Results m fun l s _ t => m.abi l s t
      execution := Bounded m
      trace := PublicTrace m
      disclosure := Output m
      timing := PublicTiming m
      interaction := Interaction m } with
    calleePreconditions := Results m m.mappedCalls
    integrationClaims := Results m m.mappedCalls ∧ Interaction m }

end Quic.DerSigGet
