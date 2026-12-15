import Expected.QuicPut24Contract
import Requirements.QuicAssignIDs

namespace Quic.AssignIDs

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved)

def linkedEntry : Profile → Address
  | .linuxArm => 0x253960
  | .macosArm => 0x100014810
  | .windowsArm => 0x14001dac0
  | .linuxX86 => 0x243a30
  | .macosX86 => 0x1000153b0
  | .windowsX86 => 0x14001f880
  | .linuxRV => 0x57dc0

def linkedCalls : Profile → List Address
  | .linuxArm => [0x253a48, 0x256740]
  | .macosArm => [0x1000148f8, 0x1000175f0]
  | .windowsArm => [0x14001dba8, 0x1400208a0]
  | .linuxX86 => [0x243b05, 0x24684c]
  | .macosX86 => [0x100015485, 0x1000181cc]
  | .windowsX86 => [0x14001f955, 0x14002269c]
  | .linuxRV => [0x57e72, 0x5a416]

def fetchExtent : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 116
  | .linuxX86 | .macosX86 | .windowsX86 => 107
  | .linuxRV => 90

def address (base : Address) (offset : Nat) : Address := base + BitVec.ofNat 64 offset

def returnPC {profile : Profile} (l : Load profile) : Address :=
  address l.actualCall profile.callLength

/-- Values that describe accessible buffers, independently of their header bytes. -/
structure Layout where
  state : Address
  offset : Address
  extent : Nat
  connectionCount : Nat
  connectionIndex : Nat
  streamCount : Nat
  heap : Nat
  deriving DecidableEq

def Layout.connOffset (b : Layout) : Nat := headerSize + b.connectionIndex * connectionSize

def Layout.streamOffset (b : Layout) : Nat := headerSize + b.connectionCount * connectionSize

def Layout.conn (b : Layout) : Address := address b.state b.connOffset

def Layout.stream (b : Layout) (slot : Nat) : Address :=
  address b.state (b.streamOffset + slot * streamSize)

def Layout.stateRegion (b : Layout) : Region := ⟨b.state, b.extent⟩

def Layout.offsetRegion (b : Layout) : Region := ⟨b.offset, 8⟩

def Layout.openedWord (b : Layout) : Address := address b.conn openedOffset

def Layout.idWord (b : Layout) (slot : Nat) : Address := address (b.stream slot) idOffset

def enabled (server : Bool) : Word := if server then 1 else 0

def initialID (s : Stream) : Word := s.id.elim noID fun v => BitVec.ofNat 64 v.val

def headWord (xs : List Stream) : Word :=
  xs.head?.elim noSlot fun s => BitVec.ofNat 64 s.slot

structure WellFormed (b : Layout) (input : Input) : Prop where
  bValid : b.stateRegion.Valid
  offsetValid : b.offsetRegion.Valid
  stateAligned : b.state.toNat % 8 = 0
  offsetAligned : b.offset.toNat % 8 = 0
  countBound : b.connectionCount < 65536
  connectionIn : b.connectionIndex < b.connectionCount
  streamsBounded : b.streamCount ≤ 1048576
  tableIn : b.streamOffset + b.streamCount * streamSize ≤ b.heap
  heapIn : b.heap ≤ b.extent
  extentWord : b.extent < 2 ^ 64
  heapAligned : b.heap % 64 = 0
  slots : ∀ s ∈ input.newestFirst, s.slot < b.streamCount
  valid : Valid input
  localHistory : ∀ s ∈ input.newestFirst, ∀ n ∈ s.id,
    n.val % 4 = (if input.server then 1 else 0) → n.val / 4 < input.opened

def listImage (b : Layout) (read : Address → Word) : List Stream → Prop
  | [] => True
  | s :: tail => read (b.idWord s.slot) = initialID s ∧
    read (address (b.stream s.slot) nextOffset) = headWord tail ∧ listImage b read tail

structure LayoutAgreement (b : Layout) (input : Input) (read : Address → Word) : Prop where
  locatorWord : read b.offset = BitVec.ofNat 64 b.connOffset
  sizeWord : read (address b.state extentOffset) = BitVec.ofNat 64 b.extent
  versionWord : read (address b.state versionOffset) = BitVec.ofNat 64 layoutVersion
  connTableWord : read (address b.state connectionTableOffset) = BitVec.ofNat 64 headerSize
  connCountWord : read (address b.state connectionCountOffset) = BitVec.ofNat 64 b.connectionCount
  streamTableWord : read (address b.state streamTableOffset) = BitVec.ofNat 64 b.streamOffset
  streamCountWord : read (address b.state streamCountOffset) = BitVec.ofNat 64 b.streamCount
  heapWord : read (address b.state heapOffset) = BitVec.ofNat 64 b.heap
  roleWord : read (address b.conn roleOffset) = enabled input.server
  peerLimitWord : read (address b.conn peerLimitOffset) = BitVec.ofNat 64 input.peerLimit.val
  countWord : read b.openedWord = BitVec.ofNat 64 input.opened
  firstWord : read (address b.conn headOffset) = headWord input.newestFirst
  linkedWords : listImage b read input.newestFirst

/-- Agreed controls include ID availability, with assigned ID values omitted. -/
structure Public where
  entry : Address
  returnPC : Address
  stack : Address
  layout : Layout
  server : Bool
  localCount : Nat
  peerLimit : Nat
  links : List (Nat × Bool)
  deriving DecidableEq

def publicKey {p : Profile} (l : Load p) (sp : Address) (b : Layout) (input : Input) : Public :=
  ⟨l.actualEntry, returnPC l, sp, b, input.server, input.opened, input.peerLimit.val,
    input.newestFirst.map (fun s => (s.slot, s.id.isNone))⟩

def codeRegion (p : Profile) (k : Public) : Region := ⟨k.entry, fetchExtent p⟩

def stackRegion (p : Profile) (k : Public) : Region := ⟨k.stack, p.stack⟩

structure Geometry (p : Profile) (k : Public) : Prop where
  validCode : (codeRegion p k).Valid
  validStack : (stackRegion p k).Valid
  separate : List.Pairwise Region.Disjoint
    [k.layout.stateRegion, k.layout.offsetRegion, codeRegion p k, stackRegion p k]
  resume : ¬ (codeRegion p k).Contains k.returnPC

structure Borrowed (p : Profile) (k : Public) (outside : List (Region × Bool)) : Prop where
  state : ∀ r ∈ outside, Quic.Put24.Contract.AllowsConcurrent k.layout.stateRegion r.1 true r.2
  reads : ∀ a ∈ [k.layout.offsetRegion, codeRegion p k, stackRegion p k], ∀ r ∈ outside,
    Quic.Put24.Contract.AllowsConcurrent a r.1 false r.2

def readAddresses (k : Public) : List Address :=
  let b := k.layout
  [b.offset, address b.state streamTableOffset, b.openedWord,
   address b.conn roleOffset, address b.conn peerLimitOffset, address b.conn headOffset] ++
    k.links.flatMap fun (slot, _) => [b.idWord slot, address (b.stream slot) nextOffset]

def writeAddresses (k : Public) : List Address :=
  k.layout.openedWord :: k.links.filterMap fun (slot, pending) =>
    if pending then some (k.layout.idWord slot) else none

structure Access where
  pc : Address
  fetchWidth : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def Fits (r : Region) (a : Address) (w : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + w ≤ r.base.toNat + r.size

def Allowed (p : Profile) (k : Public) (a : Access) : Prop :=
  0 < a.fetchWidth ∧ Fits (codeRegion p k) a.pc a.fetchWidth ∧
  (∀ q n, a.read = some (q, n) →
    (q ∈ readAddresses k ∧ n = 8 ∧
      (Fits k.layout.stateRegion q n ∨ Fits k.layout.offsetRegion q n)) ∨
    (p.stack = 8 ∧ q = k.stack ∧ n = 8 ∧ Fits (stackRegion p k) q n)) ∧
  (∀ q n, a.write = some (q, n) →
    q ∈ writeAddresses k ∧ n = 8 ∧ Fits k.layout.stateRegion q n)

/-- Only words changed by the reference may differ, even for a call with
no credit or no pending streams. -/
def changedWords (b : Layout) (out : Outcome) : List Region :=
  let streams := out.assignments.map fun a => ⟨b.idWord a.slot, 8⟩
  if out.assignments.isEmpty then streams else ⟨b.openedWord, 8⟩ :: streams

structure Model (p : Profile) where
  State : Type
  image : List UInt8
  entry : Load p → State → Prop
  key : Load p → State → Public
  input : State → Input
  outside : State → List (Region × Bool)
  run : Load p → State → List Access → State → Prop
  byte : State → Address → BitVec 8
  word : State → Address → Word
  status : State → Word
  abi : Load p → State → State → Prop
  permissions : State → State → Prop
  effects : State → State → Prop

def Across {p : Profile} (m : Model p) (Q : Load p → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → Q l s es t

def Pair {p : Profile} (m : Model p) (Q : List Access → List Access → Prop) : Prop :=
  ∀ l l' s s' es es' t t', m.entry l s → m.entry l' s' →
    m.run l s es t → m.run l' s' es' t' → m.key l s = m.key l' s' → Q es es'

def OutcomeAgrees {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  let out := reference (m.input s)
  m.word t k.layout.openedWord = BitVec.ofNat 64 out.opened ∧
  ∀ a ∈ out.assignments, m.word t (k.layout.idWord a.slot) = BitVec.ofNat 64 a.id

def Frame {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.permissions s t ∧
  ∀ a, (∀ r ∈ changedWords k.layout (reference (m.input s)), ¬ r.Contains a) →
    m.byte t a = m.byte s a

def Disp {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.status t = status ∧ OutcomeAgrees m k s t ∧ Frame m k s t

def requirements {p : Profile} (m : Model p) : Baseline.Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Across m fun _ _ _ t => m.status t = status
    capacity := Across m fun _ _ _ t => m.status t ≠ 1
    output := Across m fun l s _ t => OutcomeAgrees m (m.key l s) s t
    independence := Across m fun l s _ t => OutcomeAgrees m (m.key l s) s t
    rollback := Across m fun _ s _ t => m.status t ≠ 0 → ∀ a, m.byte t a = m.byte s a
    commits := Across m fun l s _ t => Disp m (m.key l s) s t
    footprint := Across m fun l s es t =>
      Borrowed p (m.key l s) (m.outside s) ∧ Frame m (m.key l s) s t ∧
        ∀ a ∈ es, Allowed p (m.key l s) a
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun l s es _ => es.length ≤ workBound (m.key l s).links.length
    trace := Pair m Eq
    disclosure := Across m fun l s _ t => Disp m (m.key l s) s t
    timing := ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum
    interaction := Across m fun _ s _ t => m.effects s t }

end Quic.AssignIDs
