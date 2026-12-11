import Models.QuicHistoryReserveImages
import Requirements.QuicHistoryReserve

namespace Quic.HistoryReserve.Registered

open Linked

/-- The state decoder gets these extents from initialized portable metadata.
Free buddies include the header and are ordered by the allocator's search
policy. The request and frame are outside the portable state. -/
structure Input where
  profile : Profile
  bytes : Nat
  heap : Extent
  connection : Extent
  sentBlock : Extent
  historyBlock : Option Extent
  freeBlocks : List (Nat × Extent)
  requestSlots : Nat
  firstRTT : Option Nat
  ring : List Endpoint
  history : History
  readByte : Nat → UInt8

def Admitted (input : Input) : Prop :=
  input.bytes < 2 ^ 41 ∧ HeapSize input.heap.bytes ∧
  input.heap.Fits input.bytes ∧ input.connection.Fits input.bytes ∧
  input.connection.Disjoint input.heap ∧
  input.heap.start ≤ input.sentBlock.start ∧
  input.sentBlock.Fits (input.heap.start + input.heap.bytes) ∧
  (∃ order, 7 ≤ order ∧ order ≤ 40 ∧ input.sentBlock.bytes = 2 ^ order) ∧
  input.ring.length ≤ (input.sentBlock.bytes - 16) / 128 ∧
  input.ring.Pairwise (fun a b => a.time ≤ b.time) ∧
  input.history.entries.Pairwise (fun a b => a.time ≤ b.time) ∧
  input.history.entries.length ≤ input.history.capacity ∧
  (match input.historyBlock with
   | none => input.history.capacity = 0
   | some block =>
     input.heap.start ≤ block.start ∧ block.Fits (input.heap.start + input.heap.bytes) ∧
     block.Disjoint input.sentBlock ∧
     (∃ order, 6 ≤ order ∧ order ≤ 40 ∧ block.bytes = 2 ^ order) ∧
     16 + input.history.capacity * 24 ≤ block.bytes) ∧
  input.requestSlots < 2 ^ 64

def requestedExtent (input : Input) : Nat :=
  16 + 24 * (input.requestSlots +
    (mandatorySuffix input.firstRTT input.ring input.history.entries).length)

def needsReplacement (input : Input) : Prop :=
  input.history.capacity < input.requestSlots +
    (mandatorySuffix input.firstRTT input.ring input.history.entries).length

/-- The smallest fitting allocation order can split any sufficiently large
free block. The current history block is held until after publication. -/
def AvailableOrder (input : Input) (order : Nat) : Prop :=
  6 ≤ order ∧ order ≤ 40 ∧ requestedExtent input ≤ 2 ^ order ∧
  (order = 6 ∨ 2 ^ (order - 1) < requestedExtent input) ∧
  ∃ block ∈ input.freeBlocks, order ≤ block.1

def reference (input : Input) (order : Option Nat) : Option History :=
  reserve input.history input.firstRTT input.ring input.requestSlots order

def AllocationChoice (input : Input) (order : Option Nat) : Prop :=
  match order with
  | none => needsReplacement input → ¬ ∃ k, AvailableOrder input k
  | some k => needsReplacement input ∧ AvailableOrder input k

structure Result where
  status : Nat
  history : History
  block : Option Extent
  bytes : Nat → UInt8

def ByteRollback (input : Input) (result : Result) : Prop :=
  ∀ offset < input.bytes, result.bytes offset = input.readByte offset

def ValueResult (input : Input) (order : Option Nat) (result : Result) : Prop :=
  match reference input order with
  | none => result.status = 1 ∧ ByteRollback input result
  | some expected =>
    result.status = 0 ∧ result.history = expected ∧
    expected.entries.length + input.requestSlots ≤ expected.capacity ∧
    (match order with
     | none => result.block = input.historyBlock
     | some k => ∃ block, result.block = some block ∧
       AllocationResult input.bytes input.heap.bytes
         (requestedExtent input - 16) input.heap
         (input.sentBlock :: input.historyBlock.toList) block k)

end Quic.HistoryReserve.Registered
