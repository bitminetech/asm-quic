import Expected.QuicPut24Contract
import Reference.QuicCryptoUnacked
import EthLib.Base.ByteOrder

namespace Quic.CryptoUnacked

open Quic.Baseline
open Quic.Put24.Contract (Profile Load LoadPreserved AllowsConcurrent)

def address (base : Address) (offset : Nat) : Address :=
  base + BitVec.ofNat 64 offset

def connectionSize : Nat := 2520
def ringBaseOffset : Nat := 2192
def capacityOffset : Nat := 2200
def headOffset : Nat := 2208
def countOffset : Nat := 2216
def sentOffset (space : Nat) : Nat := 728 + 496 * space
def recordSize : Nat := 128
def spaceOffset : Nat := 18
def flagsOffset : Nat := 19
def frameCountOffset : Nat := 20
def frameOffset (index : Nat) : Nat := 24 + 16 * index
def packedOffset (index : Nat) : Nat := 32 + 16 * index

structure Layout where
  state : Address
  extent : Nat
  request : Address
  result : Address
  connOffset : Nat
  ringOffset : Nat
  capacity : Nat
  head : Nat
  count : Nat
  space : UInt8
  deriving DecidableEq

def Layout.stateRegion (l : Layout) : Region := ⟨l.state, l.extent⟩
def Layout.requestRegion (l : Layout) : Region := ⟨l.request, 16⟩
def Layout.resultRegion (l : Layout) : Region := ⟨l.result, 8⟩
def Layout.conn (l : Layout) : Address := address l.state l.connOffset
def Layout.sent (l : Layout) : Address := address l.conn (sentOffset l.space.toNat)
def Layout.ring (l : Layout) : Address := address l.state l.ringOffset
def Layout.slot (l : Layout) (index : Nat) : Address :=
  address l.ring (recordSize * ((l.head + index) % l.capacity))
def Layout.record (l : Layout) (slots : Nat → Record) (j : Nat) : Record :=
  slots ((l.head + j) % l.capacity)

/-- Accessible extents are supplied independently of the encoded offsets. -/
structure WellFormed (l : Layout) (slots : Nat → Record) : Prop where
  stateValid : l.stateRegion.Valid
  requestValid : l.requestRegion.Valid
  resultValid : l.resultRegion.Valid
  stateAligned : l.state.toNat % 8 = 0
  requestAligned : l.request.toNat % 8 = 0
  resultAligned : l.result.toNat % 8 = 0
  connectionAligned : l.connOffset % 8 = 0
  connectionFits : l.connOffset + connectionSize ≤ l.extent
  spaceInRange : l.space.toNat < 3
  countInRange : l.count ≤ l.capacity
  capacityLimit : l.capacity ≤ 131071
  headInRange : 0 < l.count → l.head < l.capacity
  ringAligned : 0 < l.count → l.ringOffset % 8 = 0
  ringFits : 0 < l.count → l.ringOffset + l.capacity * recordSize ≤ l.extent
  ringSeparate : 0 < l.count →
    Region.Disjoint ⟨l.conn, connectionSize⟩ ⟨l.ring, l.capacity * recordSize⟩
  frameLimit : ∀ j < l.count, let record := l.record slots j
    record.live = true → record.space = l.space → record.frames.length ≤ 6

def readWord (read : Address → BitVec 8) (ptr : Address) : Address :=
  BitVec.ofNat 64 (EthLib.Base.ByteOrder.ofLE
    (Vector.ofFn (fun i : Fin 8 => UInt8.ofBitVec (read (address ptr i.val)))))

structure Agreement (l : Layout) (sent : UInt64) (slots : Nat → Record)
    (byte : Address → BitVec 8) : Prop where
  connection : readWord byte l.request = BitVec.ofNat 64 l.connOffset
  space : readWord byte (address l.request 8) = l.space.toBitVec.setWidth 64
  sent : readWord byte l.sent = sent.toBitVec
  count : readWord byte (address l.conn countOffset) = BitVec.ofNat 64 l.count
  ring : 0 < l.count → readWord byte (address l.conn ringBaseOffset) = BitVec.ofNat 64 l.ringOffset
  capacity : 0 < l.count →
    readWord byte (address l.conn capacityOffset) = BitVec.ofNat 64 l.capacity
  head : 0 < l.count → readWord byte (address l.conn headOffset) = BitVec.ofNat 64 l.head
  live : ∀ j < l.count,
    (byte (address (l.slot j) flagsOffset)).getLsbD 0 = (l.record slots j).live
  recordSpace : ∀ j < l.count, (l.record slots j).live = true →
    byte (address (l.slot j) spaceOffset) = (l.record slots j).space.toBitVec
  frameCount : ∀ j < l.count, (l.record slots j).live = true → (l.record slots j).space = l.space →
    byte (address (l.slot j) frameCountOffset) =
      BitVec.ofNat 8 (l.record slots j).frames.length
  kind : ∀ j < l.count, (l.record slots j).live = true → (l.record slots j).space = l.space →
    ∀ i (hi : i < (l.record slots j).frames.length),
      byte (address (l.slot j) (frameOffset i)) = ((l.record slots j).frames[i]).kind.toBitVec
  packed : ∀ j < l.count, (l.record slots j).live = true → (l.record slots j).space = l.space →
    ∀ i (hi : i < (l.record slots j).frames.length), ((l.record slots j).frames[i]).kind = 1 →
      readWord byte (address (l.slot j) (packedOffset i)) =
        ((l.record slots j).frames[i]).offsetAndLength.toBitVec

inductive RecordShape where
  | dead
  | unrelated
  | selected (cryptoRefs : List Bool)
  deriving DecidableEq

def recordShape (space : UInt8) (record : Record) : RecordShape :=
  if record.live then
    if record.space == space then .selected (record.frames.map fun frame => frame.kind == 1)
    else .unrelated
  else .dead

structure Public where
  entry : Address
  caller : Address
  continuation : Address
  stack : Address
  layout : Layout
  records : List RecordShape
  deriving DecidableEq

def publicKey {p : Profile} (load : Load p) (stack : Address) (l : Layout)
    (slots : Nat → Record) : Public :=
  ⟨load.actualEntry, load.actualCall, address load.actualCall p.callLength, stack, l,
    (occupied l.head l.count l.capacity slots).map (recordShape l.space)⟩

def stackRegion (p : Profile) (k : Public) : Region :=
  if p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86 then ⟨k.stack - 8, 16⟩
  else ⟨k.stack, 0⟩

def Geometry (p : Profile) (codeSize callerSize : Nat) (k : Public) : Prop :=
  let code : Region := ⟨k.entry, codeSize⟩
  let caller : Region := ⟨k.caller, callerSize⟩
  let stack := stackRegion p k
  code.Valid ∧ caller.Valid ∧ stack.Valid ∧
    (∀ r ∈ [k.layout.stateRegion, k.layout.requestRegion, code, caller, stack],
      k.layout.resultRegion.Disjoint r) ∧
    (∀ r ∈ [k.layout.stateRegion, k.layout.requestRegion, code, caller], stack.Disjoint r) ∧
    ¬ code.Contains k.continuation

structure Borrowed (p : Profile) (codeSize callerSize : Nat) (k : Public)
    (outside : List (Region × Bool)) : Prop where
  input : ∀ a ∈ [k.layout.stateRegion, k.layout.requestRegion,
      (Region.mk k.entry codeSize), (Region.mk k.caller callerSize)],
      ∀ r ∈ outside, AllowsConcurrent a r.1 false r.2
  output : ∀ r ∈ outside, AllowsConcurrent k.layout.resultRegion r.1 true r.2
  stack : ∀ r ∈ outside, AllowsConcurrent (stackRegion p k) r.1 true r.2

structure Access where
  pc : Address
  fetchWidth : Nat
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def fits (r : Region) (a : Address) (n : Nat) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ r.base.toNat + r.size

def Allowed (p : Profile) (codeSize : Nat) (k : Public) (e : Access) : Prop :=
  0 < e.fetchWidth ∧ fits ⟨k.entry, codeSize⟩ e.pc e.fetchWidth ∧
  (∀ a n, e.read = some (a, n) →
    fits k.layout.stateRegion a n ∨ fits k.layout.requestRegion a n ∨ fits (stackRegion p k) a n) ∧
  (∀ a n, e.write = some (a, n) →
    fits k.layout.resultRegion a n ∨ fits (stackRegion p k) a n)

def workBound (count : Nat) : Nat := 36 + count * (18 + 6 * 22)

def expected (l : Layout) (sent : UInt64) (slots : Nat → Record) : UInt64 :=
  firstUnacked l.space sent (occupied l.head l.count l.capacity slots)

structure Model (p : Profile) where
  State : Type
  image : List UInt8
  codeSize : Nat
  callerSize : Nat
  entry : Load p → State → Prop
  key : Load p → State → Public
  outside : State → List (Region × Bool)
  sent : State → UInt64
  slots : State → Nat → Record
  run : Load p → State → List Access → State → Prop
  byte : State → Address → BitVec 8
  status : State → Address
  abi : Load p → State → State → Prop
  permissions : State → State → Prop
  effects : State → State → Prop

def Across {p : Profile} (m : Model p)
    (Q : Load p → m.State → List Access → m.State → Prop) : Prop :=
  ∀ l s es t, m.entry l s → m.run l s es t → Q l s es t

def Pair {p : Profile} (m : Model p) (Q : List Access → List Access → Prop) : Prop :=
  ∀ l l' s s' es es' t t', m.entry l s → m.entry l' s' →
    m.run l s es t → m.run l' s' es' t' → m.key l s = m.key l' s' → Q es es'

def Output {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  ∀ i : Fin 8, m.byte t (address k.layout.result i.val) =
    (EthLib.Base.ByteOrder.toLE 8 (expected k.layout (m.sent s) (m.slots s)).toNat)[i].toBitVec

def MemoryFrame {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.permissions s t ∧
  ∀ a, ¬ k.layout.resultRegion.Contains a → ¬ (stackRegion p k).Contains a →
    m.byte t a = m.byte s a

def Committed {p : Profile} (m : Model p) (k : Public) (s t : m.State) : Prop :=
  m.status t = 0 ∧ Output m k s t ∧ MemoryFrame m k s t

def requirements {p : Profile} (m : Model p) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := m.image
    loading := LoadPreserved p
    status := Across m fun _ _ _ t => m.status t = 0
    capacity := Across m fun _ _ _ t => m.status t ≠ 1
    output := Across m fun l s _ t => Output m (m.key l s) s t
    independence := Across m fun l s _ t => Output m (m.key l s) s t
    rollback := Across m fun _ s _ t => m.status t ≠ 0 → ∀ a, m.byte t a = m.byte s a
    commits := Across m fun l s _ t => Committed m (m.key l s) s t
    footprint := Across m fun l s es t =>
      Borrowed p m.codeSize m.callerSize (m.key l s) (m.outside s) ∧
      MemoryFrame m (m.key l s) s t ∧ ∀ e ∈ es, Allowed p m.codeSize (m.key l s) e
    abi := Across m fun l s _ t => m.abi l s t
    execution := (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m fun l s es _ => es.length ≤ workBound (m.key l s).layout.count
    trace := Pair m Eq
    disclosure := Across m fun l s _ t => Committed m (m.key l s) s t
    timing := ∀ (charge : Access → Nat), Pair m fun x y => (x.map charge).sum = (y.map charge).sum
    interaction := Across m fun _ s _ t => m.effects s t }

end Quic.CryptoUnacked
