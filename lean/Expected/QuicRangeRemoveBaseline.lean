import Expected.QuicPut24Contract
import Expected.QuicRangeRemoveContract

namespace Quic.RangeRemove.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile LoadPreserved)

structure Site where
  displacement : Nat
  call : List UInt8
  continuation : List UInt8

def linkedEntry : Profile → Address
  | .linuxX86 => 0x242410
  | .windowsX86 => 0x14001e260
  | .macosX86 => 0x100013d90
  | .linuxArm => 0x252380
  | .windowsArm => 0x14001c4e0
  | .macosArm => 0x100013230
  | .linuxRV => 0x56ae0

def site : Profile → Site
  | .linuxX86 | .macosX86 | .windowsX86 =>
    ⟨222, [0xe8, 0xd9, 0x00, 0x00, 0x00], [0xeb, 0x3e]⟩
  | .linuxArm | .macosArm | .windowsArm =>
    ⟨264, [0x42, 0x00, 0x00, 0x94], [0x11, 0x00, 0x00, 0x14]⟩
  | .linuxRV =>
    ⟨198, [0xef, 0x00, 0x60, 0x0c], [0x25, 0xa0]⟩

def returnPC {profile : Profile} (load : Load profile) : Address :=
  load.actualCall + BitVec.ofNat 64 profile.callLength

def Linked (profile : Profile) (load : Load profile) (read : Address → BitVec 8)
    (state : Region) : Prop :=
  let incoming := site profile
  let text := incoming.call ++ incoming.continuation
  let edge : Region := ⟨load.actualCall, text.length⟩
  load.linkedEntry = linkedEntry profile ∧
  load.linkedCall = linkedEntry profile - BitVec.ofNat 64 incoming.displacement ∧
  load.displacement = BitVec.ofNat 64 incoming.displacement ∧
  edge.Valid ∧ state.Disjoint edge ∧
  ∀ i (h : i < text.length), read (load.actualCall + BitVec.ofNat 64 i) = text[i].toBitVec

structure Public where
  base : Address
  state : Address
  indexPtr : Address
  sp : Address
  continuation : Address
  count : Nat
  index : Nat
  deriving DecidableEq

abbrev Valid (p : Public) : Prop := p.count ≤ capacity ∧ p.index < p.count

def Changed (p : Public) (space a : Nat) : Prop :=
  Valid p ∧
    ((space + countOffset ≤ a ∧ a < space + countOffset + 8) ∨
     (slotAddress space p.index ≤ a ∧ a < slotAddress space (p.count - 1)))

def Widths (p : Public) (space : Nat) (a : Nat) : Prop :=
  Changed p space a → space ≤ a ∧ a < space + spaceSize

def duration {Event : Type} (retireCost : Nat) (eventCost : Event → Nat) (trace : List Event) : Nat :=
  trace.length * retireCost + (trace.map eventCost).sum

/-- A site outside the checked ordinary-instruction roster has an
unclassified effect. The runner binds this roster to the decoded leaf. -/
def actions {Event : Type} (ordinary : List Address) (pc : Event → Address)
    (trace : List Event) : List Quic.Put24.Contract.ExternalAction :=
  trace.filterMap fun e => if pc e ∈ ordinary then none else some .os

inductive Data where
  | read (address : Address)
  | write (address : Address)

def withinWord (r : Region) (a : Address) : Prop :=
  ∀ k, k < 8 → r.Contains (a + BitVec.ofNat 64 k)

def permitted (p : Public) (stackRead : Bool) (d : Option Data) : Prop :=
  match d with
  | none => True
  | some (.read a) =>
    withinWord ⟨p.state, spaceSize⟩ a ∨ withinWord ⟨p.indexPtr, 8⟩ a ∨
      (stackRead = true ∧ withinWord ⟨p.sp, 8⟩ a)
  | some (.write a) => withinWord ⟨p.state, spaceSize⟩ a

/-- Each field is instantiated using a concrete fetched transition relation, publicKey
trace, ABI frame and byte projection for one site in the executable. -/
structure Model (profile : Profile) where
  Initial : Type
  Final : Type
  Event : Type
  image : List UInt8
  entry : Load profile → Initial → Prop
  run : Load profile → Initial → List Event → Final → Prop
  publicKey : Load profile → Initial → Public
  trace : Load profile → Initial → List Event
  inputBytes : Initial → ByteMemory
  outputBytes : Final → ByteMemory
  stateAddress : Initial → Nat
  statusWord : Final → BitVec 64
  returned : Load profile → Initial → Final → Prop
  data : Event → Option Data
  stackRead : Bool
  stepBound : Nat
  externalActions : Load profile → List Event → List Quic.Put24.Contract.ExternalAction

def Executions {profile : Profile} (m : Model profile)
    (P : Load profile → m.Initial → m.Final → Prop) : Prop :=
  ∀ load s t, m.entry load s → m.run load s (m.trace load s) t → P load s t

def Executes {profile : Profile} (m : Model profile) : Prop :=
  ∀ load s, m.entry load s → ∃ t, m.run load s (m.trace load s) t

def ByteResult {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s t =>
    m.outputBytes t = memoryAfter (m.inputBytes s) (m.stateAddress s)
      (m.publicKey load s).count (m.publicKey load s).index

def Rollback {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s t => ¬ Valid (m.publicKey load s) → m.outputBytes t = m.inputBytes s

def Frame {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s t => ∀ a,
    Widths (m.publicKey load s) (m.stateAddress s) a ∧
    (¬ Changed (m.publicKey load s) (m.stateAddress s) a → m.outputBytes t a = m.inputBytes s a)

def DataBounds {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ => ∀ e ∈ m.trace load s, permitted (m.publicKey load s) m.stackRead (m.data e)

def PublicTrace {profile : Profile} (m : Model profile) : Prop :=
  ∀ load other s u, m.entry load s → m.entry other u →
    m.publicKey load s = m.publicKey other u → m.trace load s = m.trace other u

def PublicTime {profile : Profile} (m : Model profile) : Prop :=
  ∀ load other s u, m.entry load s → m.entry other u →
    m.publicKey load s = m.publicKey other u → ∀ charge cost,
      duration charge cost (m.trace load s) = duration charge cost (m.trace other u)

def Internal {profile : Profile} (m : Model profile) : Prop :=
  Executions m fun load s _ => m.externalActions load (m.trace load s) = []

def Bounded {profile : Profile} (m : Model profile) : Prop :=
  Executes m ∧ Executions m fun load s _ => (m.trace load s).length ≤ m.stepBound

def requirements {profile : Profile} (m : Model profile) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved profile
    status := Executions m fun load s t =>
      m.statusWord t = (status (m.publicKey load s).count (m.publicKey load s).index).toBitVec
    capacity := Executions m fun load s t =>
      m.statusWord t = if Valid (m.publicKey load s) then 0 else 2
    output := ByteResult m
    independence := Executions m fun load s t => ∀ a,
      Changed (m.publicKey load s) (m.stateAddress s) a →
      m.outputBytes t a = if a < m.stateAddress s + countOffset + 8 then
        UInt8.ofNat (((m.publicKey load s).count - 1) / 256 ^ (a - (m.stateAddress s + countOffset)))
        else m.inputBytes s (a+16)
    rollback := Rollback m
    commits := Rollback m ∧ ByteResult m
    footprint := Frame m ∧ DataBounds m
    abi := Executions m fun load s t => m.returned load s t
    execution := Bounded m
    trace := PublicTrace m
    disclosure := ByteResult m ∧ Frame m
    timing := PublicTime m
    interaction := Internal m }

end Quic.RangeRemove.Registered
