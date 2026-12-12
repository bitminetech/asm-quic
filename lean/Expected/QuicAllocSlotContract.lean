import Expected.QuicPut24Contract
import Reference.QuicAllocSlot

namespace Quic.AllocSlot.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile LoadPreserved ExternalAction)

structure Public where
  entry : Address
  table : Address
  countPtr : Address
  stridePtr : Address
  output : Address
  stack : Address
  continuation : Address
  count : Nat
  stride : Nat
  selected : Option Nat
  deriving DecidableEq

def Public.tableRegion (p : Public) : Region := ⟨p.table, p.count * p.stride⟩
def Public.outputRegion (p : Public) : Region := ⟨p.output, 8⟩

def tableBytes (mem : Bytes) (table : Nat) : Bytes := fun a => mem (table + a)

def publicKey (entry table countPtr stridePtr output stack continuation : Address) (mem : Bytes) : Public :=
  let count := readLE mem countPtr.toNat 8
  let stride := readLE mem stridePtr.toNat 8
  ⟨entry, table, countPtr, stridePtr, output, stack, continuation, count, stride,
    select (tableBytes mem table.toNat) count stride⟩

def RegionFits (r : Region) (address : Address) (width : Nat) : Prop :=
  r.base.toNat ≤ address.toNat ∧ address.toNat + width ≤ r.base.toNat + r.size

structure Leases (p : Public) (text stackBytes : Nat) : Prop where
  stride : supportedStride p.stride
  valid : ∀ r ∈ [p.tableRegion, p.outputRegion, ⟨p.countPtr, 8⟩, ⟨p.stridePtr, 8⟩,
    ⟨p.entry, text⟩, ⟨p.stack, stackBytes⟩], r.Valid
  aligned : ∀ a ∈ [p.table, p.countPtr, p.stridePtr, p.output], a.toNat % 8 = 0
  tableApart : ∀ r ∈ [p.outputRegion, ⟨p.countPtr, 8⟩, ⟨p.stridePtr, 8⟩,
    ⟨p.entry, text⟩, ⟨p.stack, stackBytes⟩], p.tableRegion.Disjoint r
  outputApart : ∀ r ∈ [⟨p.countPtr, 8⟩, ⟨p.stridePtr, 8⟩, ⟨p.entry, text⟩,
    ⟨p.stack, stackBytes⟩], p.outputRegion.Disjoint r
  returnOutside : ¬ (Region.mk p.entry text).Contains p.continuation

inductive Access where
  | read | write
  deriving DecidableEq

structure Event where
  pc : Address
  width : Nat
  data : Option (Access × Address × Nat) := none
  deriving DecidableEq

def permitted (p : Public) (text stackBytes : Nat) (e : Event) : Prop :=
  RegionFits ⟨p.entry, text⟩ e.pc e.width ∧
  match e.data with
  | none => True
  | some (.read, address, width) =>
    RegionFits p.tableRegion address width ∨ RegionFits ⟨p.countPtr, 8⟩ address width ∨
      RegionFits ⟨p.stridePtr, 8⟩ address width ∨ RegionFits ⟨p.stack, stackBytes⟩ address width
  | some (.write, address, width) =>
    RegionFits p.tableRegion address width ∨ RegionFits p.outputRegion address width

def referenceBytes (mem : Bytes) (p : Public) (address : Nat) : UInt8 :=
  match p.selected with
  | none => mem address
  | some offset =>
    if p.output.toNat ≤ address ∧ address < p.output.toNat + 8 then
      (EthLib.Base.ByteOrder.toLE 8 offset).getD (address - p.output.toNat) 0
    else if p.table.toNat ≤ address ∧ address < p.table.toNat + p.tableRegion.size then
      byteAfter (tableBytes mem p.table.toNat) p.stride p.selected (address - p.table.toNat)
    else mem address

def Changed (p : Public) (address : Nat) : Prop :=
  ∃ offset, p.selected = some offset ∧
    ((p.output.toNat ≤ address ∧ address < p.output.toNat + 8) ∨
      (p.table.toNat + offset ≤ address ∧ address < p.table.toNat + offset + p.stride))

structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  image : List UInt8
  stackBytes : Nat
  entry : Load profile → Initial → Prop
  run : Load profile → Initial → List Event → Final → Prop
  publicKey : Load profile → Initial → Public
  trace : Public → List Event
  before : Initial → Bytes
  after : Final → Bytes
  statusWord : Final → BitVec 64
  returned : Load profile → Initial → Final → Prop
  externalActions : Load profile → List Event → List ExternalAction

def Executions {profile : Profile} (m : Model profile)
    (P : Load profile → m.Initial → List Event → m.Final → Prop) : Prop :=
  ∀ load s events t, m.entry load s → m.run load s events t → P load s events t

def ByteResult {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t => m.after t = referenceBytes (m.before s) (m.publicKey load s)

def Rollback {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t => (m.publicKey load s).selected = none → m.after t = m.before s

def Frame {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ t => ∀ address, ¬ Changed (m.publicKey load s) address →
    m.after t address = m.before s address

def Trace {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s events _ => events = m.trace (m.publicKey load s)

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Executions m fun load s _ t =>
      m.statusWord t = (status (m.publicKey load s).selected).toBitVec
    capacity := Executions m fun load s _ t =>
      m.statusWord t = if (m.publicKey load s).selected = none then 1 else 0
    output := ByteResult m
    independence := Executions m fun load s _ t =>
      let p := m.publicKey load s
      ∀ offset, p.selected = some offset → ∀ j, j < 8 →
        m.after t (p.output.toNat + j) = (EthLib.Base.ByteOrder.toLE 8 offset).getD j 0
    rollback := Rollback m
    commits := Rollback m ∧ ByteResult m
    footprint := Frame m ∧ Executions m (fun load s events _ =>
      ∀ e ∈ events, permitted (m.publicKey load s) m.image.length m.stackBytes e)
    abi := Executions m fun load s _ t => m.returned load s t
    execution :=
      (∀ load s, m.entry load s → ∃ events t, m.run load s events t) ∧
      Executions m (fun load s events _ => events.length ≤ 7 * (m.publicKey load s).count + 1600)
    trace := Trace m
    disclosure := ByteResult m ∧ Frame m
    timing := Executions m fun load s events _ => ∀ (cost : Event → Nat) (retire : Nat),
      events.length * retire + (events.map cost).sum =
        let predicted := m.trace (m.publicKey load s)
        predicted.length * retire + (predicted.map cost).sum
    interaction := Executions m fun load _ events _ => m.externalActions load events = [] }

end Quic.AllocSlot.Registered
