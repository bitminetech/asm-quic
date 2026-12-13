import Reference.QuicConnAt
import Reference.QuicDropSpaceRecords
import Proofs.Baseline
import Models.QuicDropSpaceRecordsLinked

namespace Quic.DropSpaceRecords

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)

/-- State-relative offsets with independently supplied extents for distinct
allocations. The size of the accessible state is not read from state bytes. -/
structure Layout (req : Request) (r : Ring) where
  state : Region
  input : Region
  stack : Region
  recordsExtent : Nat
  connectionCount : Nat
  connectionIndex : Nat

abbrev connectionTable := Quic.ConnAt.tableOffset
abbrev connectionStride := Quic.ConnAt.stride

def Layout.tableEnd (l : Layout req r) : Nat :=
  connectionTable + connectionStride * l.connectionCount

def Layout.records (l : Layout req r) : Region :=
  ⟨l.state.base + BitVec.ofNat 64 r.records, l.recordsExtent⟩

def Layout.connection (l : Layout req r) : Address :=
  l.state.base + BitVec.ofNat 64 req.connection

structure ValidLayout (req : Request) (r : Ring) (l : Layout req r) : Prop where
  inputRoom : 16 ≤ l.input.size
  stateValid : l.state.Valid
  inputValid : l.input.Valid
  stackValid : l.stack.Valid
  stateAligned : l.state.base.toNat % 8 = 0
  inputAligned : l.input.base.toNat % 8 = 0
  requestSeparate : l.state.Disjoint l.input
  stackSeparate : l.state.Disjoint l.stack
  inputSeparate : l.input.Disjoint l.stack
  spaceBound : req.space < 3
  connectionIndex : l.connectionIndex < l.connectionCount
  tableBound : l.connectionCount < 65536
  connectionOffset : req.connection = connectionTable + connectionStride * l.connectionIndex
  tableRoom : l.tableEnd ≤ l.state.size
  ringPresent : r.count > 0 → r.records ≠ 0
  ringHead : r.head < r.capacity ∨ (r.capacity = 0 ∧ r.head = 0)
  ringOccupied : r.count ≤ r.capacity
  capacityBound : r.capacity ≤ RingTidy.maximumCapacity
  recordsAligned : r.records % 8 = 0
  recordsRoom : RingTidy.recordSize * r.capacity ≤ l.recordsExtent
  recordsSeparate : r.capacity > 0 → l.tableEnd ≤ r.records
  recordsWithin : r.records + l.recordsExtent ≤ l.state.size

def recordFlight (info : Nat) : Nat :=
  if live info && inFlight info then packetSize info else 0

def ringFlight (state : Bytes) (r : Ring) : Nat → Nat
  | 0 => 0
  | n + 1 => ringFlight state r n + recordFlight (readWord state (r.infoOffset n))

def ringEliciting (state : Bytes) (r : Ring) (space : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let word := readWord state (r.infoOffset n)
    ringEliciting state r space n + (selected space word && word.testBit 25).toNat

def Accounting (state : Bytes) (req : Request) (r : Ring) : Prop :=
  readWord state (flight req) = ringFlight state r r.count ∧
  ∀ space < 3, readWord state (spaceOutstanding {req with space}) =
    ringEliciting state r space r.count

def WordContains (offset addr : Nat) : Prop := offset ≤ addr ∧ addr < offset + 8

def SelectedWord (state : Bytes) (req : Request) (r : Ring) (addr : Nat) : Prop :=
  ∃ i < r.count, selected req.space (readWord state (r.infoOffset i)) = true ∧
    WordContains (r.infoOffset i) addr

def MayChange (state : Bytes) (req : Request) (r : Ring) (addr : Nat) : Prop :=
  SelectedWord state req r addr ∨ WordContains (flight req) addr ∨
    WordContains (spaceOutstanding req) addr ∨
    WordContains (req.connection + 2208) addr ∨ WordContains (req.connection + 2216) addr

def ReferenceFrame : Prop :=
  ∀ state request addr,
    let req := decode request
    let r := ring state req
    ¬ MayChange state req r addr → (run state request).1 addr = state addr

structure PublicRecord where
  live : Bool
  space : Nat
  flight : Bool
  size : Nat
  deriving DecidableEq

def publicRecord (info : Nat) : PublicRecord :=
  ⟨live info, packetSpace info, inFlight info, packetSize info⟩

structure PublicRecovery where
  request : Request
  ring : Ring
  flight : Nat
  occupied : List PublicRecord
  deriving DecidableEq

def publicRecovery (state : Bytes) (req : Request) : PublicRecovery :=
  let r := ring state req
  ⟨req, r, readWord state (flight req),
    (List.range r.count).map fun i => publicRecord (readWord state (r.infoOffset i))⟩

def stepLimit (_ : Profile) (r : Ring) : Nat := 128 + 128 * r.count

def stackLimit : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 120
  | .linuxRV => 128
  | _ => 112

end Quic.DropSpaceRecords
