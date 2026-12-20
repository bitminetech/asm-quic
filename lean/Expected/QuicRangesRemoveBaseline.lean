import Expected.QuicPut24Contract
import Expected.QuicRangesRemoveContract

namespace Quic.RangesRemove.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile LoadPreserved)

structure Site where
  displacement : Int
  call : List UInt8
  continuation : List UInt8

inductive Caller where
  | advance | send
  deriving DecidableEq

def linkedEntry : Profile → Address
  | .linuxX86 => 0x245930
  | .windowsX86 => 0x140020000
  | .macosX86 => 0x1000157b0
  | .linuxArm => 0x253e70
  | .windowsArm => 0x14001e370
  | .macosArm => 0x100014d90
  | .linuxRV => 0x560c0

def site : Profile → Caller → Site
  | .linuxX86, .advance | .macosX86, .advance | .windowsX86, .advance =>
    ⟨564, [0xe8, 0x2f, 0x02, 0x00, 0x00], [0xeb, 0xb0]⟩
  | .linuxX86, .send | .macosX86, .send | .windowsX86, .send =>
    ⟨-21153, [0xe8, 0x5a, 0xad, 0xff, 0xff], [0xeb, 0x98]⟩
  | .linuxArm, .advance | .macosArm, .advance | .windowsArm, .advance =>
    ⟨708, [0xb1, 0x00, 0x00, 0x94], [0xf1, 0xff, 0xff, 0x17]⟩
  | .linuxArm, .send | .macosArm, .send | .windowsArm, .send =>
    ⟨-20372, [0x1b, 0xec, 0xff, 0x97], [0xec, 0xff, 0xff, 0x17]⟩
  | .linuxRV, .advance =>
    ⟨578, [0xef, 0x00, 0x20, 0x24], [0xf1, 0xb7]⟩
  | .linuxRV, .send =>
    ⟨-17442, [0xef, 0xb0, 0xff, 0xbd], [0x6d, 0xbf]⟩

def returnPC {profile : Profile} (load : Load profile) : Address :=
  load.actualCall + BitVec.ofNat 64 profile.callLength

def Linked (profile : Profile) (load : Load profile) (read : Address → BitVec 8)
    (state : Region) : Prop :=
  ∃ caller,
  let incoming := site profile caller
  let text := incoming.call ++ incoming.continuation
  let edge : Region := ⟨load.actualCall, text.length⟩
  load.linkedEntry = linkedEntry profile ∧
  load.linkedCall = linkedEntry profile - BitVec.ofInt 64 incoming.displacement ∧
  load.displacement = BitVec.ofInt 64 incoming.displacement ∧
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
  capacity : Nat
  deriving DecidableEq

abbrev Valid (p : Public) : Prop := p.count ≤ p.capacity ∧ p.index < p.count

def Changed (p : Public) (space a : Nat) : Prop :=
  Valid p ∧
    ((a = space) ∨
     (slotAddress space p.index ≤ a ∧ a < slotAddress space (p.count - 1)))

def Widths (p : Public) (space : Nat) (a : Nat) : Prop :=
  Changed p space a → space ≤ a ∧ a < space + listSize p.capacity

def duration {Event : Type} (retireCost : Nat) (eventCost : Event → Nat) (trace : List Event) : Nat :=
  trace.length * retireCost + (trace.map eventCost).sum

/-- A site outside the checked ordinary-instruction roster has an
unclassified effect. The runner binds this roster to the decoded leaf. -/
def actions {Event : Type} (ordinary : List Address) (pc : Event → Address)
    (trace : List Event) : List Quic.Put24.Contract.ExternalAction :=
  trace.filterMap fun e => if pc e ∈ ordinary then none else some .os

inductive Data where
  | read (address : Address) (width : Nat)
  | write (address : Address) (width : Nat)

def within (r : Region) (a : Address) (width : Nat) : Prop :=
  ∀ k, k < width → r.Contains (a + BitVec.ofNat 64 k)

def permitted (p : Public) (stackRead : Bool) (d : Option Data) : Prop :=
  match d with
  | none => True
  | some (.read a w) =>
    within ⟨p.state, listSize p.capacity⟩ a w ∨ within ⟨p.indexPtr, 16⟩ a w ∨
      (stackRead = true ∧ within ⟨p.sp, 8⟩ a w)
  | some (.write a w) => within ⟨p.state, listSize p.capacity⟩ a w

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
    m.outputBytes t = byteAfter (m.inputBytes s) (m.stateAddress s)
      (m.publicKey load s).index (m.publicKey load s).capacity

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
      m.statusWord t = (status (m.publicKey load s).count (m.publicKey load s).index (m.publicKey load s).capacity).toBitVec
    capacity := Executions m fun load s t =>
      m.statusWord t = if Valid (m.publicKey load s) then 0 else 2
    output := ByteResult m
    independence := Executions m fun load s t => ∀ a,
      Changed (m.publicKey load s) (m.stateAddress s) a →
      m.outputBytes t a = if a = m.stateAddress s then
        UInt8.ofNat ((m.publicKey load s).count - 1)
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

end Quic.RangesRemove.Registered
