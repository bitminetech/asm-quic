import Expected.QuicPut24Contract
import Reference.QuicAction

namespace Quic.Action.Registered

open Quic.Baseline Quic.Put24.Contract

structure Public where
  entry : Address
  actions : Address
  extent : Nat
  request : Address
  output : Address
  stack : Address
  returnPC : Address
  count : Nat
  requested : Nat
  deriving DecidableEq

def address (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

def Public.list (k : Public) : Region := ⟨k.actions, k.extent⟩
def Public.input (k : Public) : Region := ⟨k.request, 16⟩
def Public.result (k : Public) : Region := ⟨k.output, 8⟩
def Public.stackRegion (k : Public) (p : Profile) : Region := ⟨k.stack, p.stack⟩
def Public.code (k : Public) (image : List UInt8) : Region := ⟨k.entry, image.length⟩
def Public.actionOffset (k : Public) : Nat := listHeader + k.count
def Public.fits (k : Public) : Prop := k.actionOffset + k.requested ≤ k.extent
instance (k : Public) : Decidable k.fits := inferInstanceAs (Decidable (_ ≤ _))
def Public.requestValue (k : Public) (kind : Address) : Request := ⟨kind, k.requested⟩
def Public.commit (k : Public) (kind : Address) : Option Commit :=
  append k.extent k.count (k.requestValue kind)

structure Geometry (p : Profile) (image : List UInt8) (k : Public) : Prop where
  admitted : Admitted k.extent k.count (k.requestValue 0)
  listValid : k.list.Valid
  inputValid : k.input.Valid
  resultValid : k.result.Valid
  stackValid : (k.stackRegion p).Valid
  codeValid : (k.code image).Valid
  listAligned : k.actions.toNat % 8 = 0
  inputAligned : k.request.toNat % 8 = 0
  resultAligned : k.output.toNat % 8 = 0
  listInput : k.list.Disjoint k.input
  listResult : k.list.Disjoint k.result
  listStack : k.list.Disjoint (k.stackRegion p)
  listCode : k.list.Disjoint (k.code image)
  resultInput : k.result.Disjoint k.input
  resultStack : k.result.Disjoint (k.stackRegion p)
  resultCode : k.result.Disjoint (k.code image)
  separateReturn : ¬ (k.code image).Contains k.returnPC

structure InstructionEvent where
  pc : Address
  width : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def reads (trace : List InstructionEvent) : List (Address × Nat) :=
  trace.filterMap InstructionEvent.read

def writes (trace : List InstructionEvent) : List (Address × Nat) :=
  trace.filterMap InstructionEvent.write

def expectedReads (p : Profile) (k : Public) : List (Address × Nat) :=
  [(address k.actions 16, 8), (k.actions, 8), (address k.request 8, 8)] ++
  (if k.fits then [(k.request, 8)] else []) ++
  (if p.stack = 8 then [(k.stack, 8)] else [])

def expectedWrites (k : Public) : List (Address × Nat) :=
  if k.fits then
    ((List.range (k.requested / 8)).map fun j => (address k.actions (k.actionOffset + 8 * j), 8)) ++
      [(address k.actions 16, 8), (k.output, 8)]
  else []

def FitsRead (p : Profile) (k : Public) (access : Address × Nat) : Prop :=
  let e : Event := ⟨.read, access.1, access.2⟩
  Fits k.list e ∨ Fits k.input e ∨ Fits (k.stackRegion p) e

def FitsWrite (k : Public) (access : Address × Nat) : Prop :=
  let e : Event := ⟨.write, access.1, access.2⟩
  Fits k.list e ∨ Fits k.result e

def TraceFootprint (p : Profile) (image : List UInt8) (k : Public)
    (events : List InstructionEvent) : Prop :=
  (∀ e ∈ events, Fits (k.code image) ⟨.fetch, e.pc, e.width⟩) ∧
  (∀ access ∈ reads events, FitsRead p k access) ∧
  (∀ access ∈ writes events, FitsWrite k access)

abbrev ByteMemory := Address → BitVec 8

def Completed (k : Public) (kind : Address) (before after : ByteMemory) : Prop :=
  let appended := k.commit kind
  (∀ i < k.extent, after (address k.actions i) =
    stateByte (fun j => before (address k.actions j)) appended i) ∧
  (∀ i < 8, after (address k.output i) =
    (outputByte appended i).getD (before (address k.output i))) ∧
  (∀ a, ¬ k.list.Contains a → ¬ k.result.Contains a → after a = before a)

def FullyWritten (k : Public) (kind : Address) (after : ByteMemory) : Prop :=
  k.fits →
    (∀ i < k.requested, after (address k.actions (k.actionOffset + i)) =
      actionByte (k.requestValue kind) i) ∧
    (∀ i < 8, after (address k.actions (16 + i)) = byte (k.count + k.requested) i) ∧
    (∀ i < 8, after (address k.output i) = byte k.actionOffset i)

structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  image : List UInt8
  initial : Load profile → Initial → Prop
  key : Load profile → Initial → Public
  kind : Initial → Address
  execute : Load profile → Initial → List InstructionEvent → List ExternalAction → Final → Prop
  before : Initial → ByteMemory
  after : Final → ByteMemory
  status : Final → Address
  abi : Load profile → Initial → Final → Prop

variable {p : Profile}

def Model.All (m : Model p)
    (P : Load p → m.Initial → List InstructionEvent → List ExternalAction → m.Final → Prop) : Prop :=
  ∀ l s trace effects t, m.initial l s → m.execute l s trace effects t → P l s trace effects t

def Model.ReferenceStatus (m : Model p) : Prop :=
  m.All fun l s _ _ t => m.status t = Quic.Action.status ((m.key l s).commit (m.kind s))

def Model.Capacity (m : Model p) : Prop :=
  m.All fun l s _ _ t => (m.status t = 0 ↔ (m.key l s).fits)

def Model.ReferenceOutput (m : Model p) : Prop :=
  m.All fun l s _ _ t => Completed (m.key l s) (m.kind s) (m.before s) (m.after t)

def Model.Independent (m : Model p) : Prop :=
  m.All fun l s _ _ t => FullyWritten (m.key l s) (m.kind s) (m.after t)

def Model.Rollback (m : Model p) : Prop :=
  m.All fun _ s _ effects t => m.status t ≠ 0 → m.after t = m.before s ∧ effects = []

def Model.CommitOrder (m : Model p) : Prop :=
  m.All fun l s trace _ t => writes trace = expectedWrites (m.key l s) ∧
    (m.status t = 0 ↔ (m.key l s).fits)

def Model.Footprint (m : Model p) : Prop :=
  m.All fun l s trace _ _ => TraceFootprint p m.image (m.key l s) trace ∧
    reads trace = expectedReads p (m.key l s) ∧ writes trace = expectedWrites (m.key l s)

def Model.Interaction (m : Model p) : Prop :=
  m.All fun _ _ _ effects _ => effects = []

def Model.Bounded (m : Model p) : Prop :=
  (∀ l s, m.initial l s → ∃ trace effects t, m.execute l s trace effects t) ∧
  m.All fun l s trace _ _ =>
    trace.length ≤ if (m.key l s).fits then 19 + 4 * ((m.key l s).requested / 8 - 2) else 9

def Model.PublicTrace (m : Model p) : Prop :=
  ∀ l l' s s' es es' effects effects' t t', m.initial l s → m.initial l' s' →
    m.execute l s es effects t → m.execute l' s' es' effects' t' →
    m.key l s = m.key l' s' → es = es' ∧ effects = effects'

def Model.PublicTiming (m : Model p) : Prop :=
  ∀ (charge : InstructionEvent → Nat) l l' s s' es es' effects effects' t t',
    m.initial l s → m.initial l' s' →
    m.execute l s es effects t → m.execute l' s' es' effects' t' →
    m.key l s = m.key l' s' → (es.map charge).sum = (es'.map charge).sum

def Model.Disclosure (m : Model p) : Prop :=
  m.ReferenceStatus ∧ m.Independent ∧ m.ReferenceOutput ∧ m.Interaction

def Model.Requirements (m : Model p) : Requirements :=
  { requirements {
      image := m.image
      loading := LoadPreserved p
      status := m.ReferenceStatus
      capacity := m.Capacity
      output := m.ReferenceOutput
      independence := m.Independent
      rollback := m.Rollback
      commits := m.CommitOrder
      footprint := m.Footprint
      abi := m.All fun l s _ _ t => m.abi l s t
      execution := m.Bounded
      trace := m.PublicTrace
      disclosure := m.Disclosure
      timing := m.PublicTiming
      interaction := m.Interaction }
    with queuedOwnership := m.CommitOrder ∧ m.Interaction }

end Quic.Action.Registered
