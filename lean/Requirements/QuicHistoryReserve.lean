import Reference.QuicHistoryReserve

namespace Quic.HistoryReserve

/-- These are portable state-relative extents. Physical placement in the
linked machine requires distinct mapped bytes and address addition without wrap. -/
structure Extent where
  start : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def Extent.Fits (extent : Extent) (size : Nat) : Prop :=
  extent.start + extent.bytes ≤ size

def Extent.Disjoint (left right : Extent) : Prop :=
  left.start + left.bytes ≤ right.start ∨ right.start + right.bytes ≤ left.start

def HeapSize (heap : Nat) : Prop := ∃ order, 16 ≤ order ∧ order ≤ 40 ∧ heap = 2 ^ order

/-- Heap allocation either acquires a disjoint block of sufficient capacity or preserves the
entire portable state. This semantic interface is separate from machine-level callee verification. -/
def AllocationResult (stateBytes heapBytes required : Nat) (heap : Extent)
    (occupied : List Extent) (result : Extent) (order : Nat) : Prop :=
  HeapSize heapBytes ∧ heap.bytes = heapBytes ∧ heap.Fits stateBytes ∧
  6 ≤ order ∧ order ≤ 40 ∧ result.bytes = 2 ^ order ∧
  heap.start ≤ result.start ∧ result.Fits (heap.start + heap.bytes) ∧
  required + 16 ≤ result.bytes ∧
  ∀ block ∈ occupied, result.Disjoint block

/-- A live ack-eliciting packet can enable an RTT sample when newly
acknowledged in the same ACK as a largest packet sent at or after it. -/
def RTTHistory (ring : List Endpoint) (history : List Entry) : Prop :=
  ∀ packet ∈ ring, Eligible packet →
    ∀ entry ∈ history, packet.time ≤ entry.time → entry ∈ mandatorySuffix ring history

def AckBarrier (low up : Nat) (history : List Entry) : Prop :=
  ∃ p ∈ history, p.acknowledged = true ∧ low < p.time ∧ p.time < up

end Quic.HistoryReserve
