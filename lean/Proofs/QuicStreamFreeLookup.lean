import Proofs.QuicStreamFreeDirectory
import Proofs.QuicStreamIndexArithmetic

namespace Quic.StreamFree

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (write_other read_write_eq)

variable {l : Layout} {m out : Bytes} {n p i start : Nat} {xs ys : List Nat}

abbrev word (x : Nat) := BitVec.ofNat 64 x

structure Arena (l : Layout) (base : BitVec 64) (size heapStart : Nat) : Prop extends Bounds l heapStart where
  aligned : base.toNat % 8 = 0
  heap : heapStart ≤ size
  valid : base.toNat + size ≤ 2 ^ 64

variable {base : BitVec 64}

theorem Arena.table_word (a : Arena l base n start) : (word l.table).toNat = l.table := by
  have := a.connBound
  unfold word Layout.table StreamAt.tableOffset
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Arena.index_word (a : Arena l base n start) (ok : i < l.streams) :
    (word i).toNat = i ∧ word i ≠ -1 := by
  have := a.streamBound
  have val : (word i).toNat = i := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨val, ?_⟩
  intro e
  rw [e] at val
  change 18446744073709551615 = i at val
  omega

theorem Arena.owner_word (a : Arena l base n start) : (word l.owner).toNat = l.owner := by
  have := a.connBound
  have := a.ownerBound
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

def Arena.connection (a : Arena l base n start) :
    ConnAt.Layout (word ConnAt.tableOffset) (word l.owner) where
  stateBase := base
  stateSize := n
  connectionCount := l.connections
  streamOffset := l.table
  stateAligned := a.aligned
  connectionsPositive := Nat.lt_of_le_of_lt (Nat.zero_le _) a.ownerBound
  connectionsBounded := a.connBound
  indexInTable := by rw [a.owner_word]; exact a.ownerBound
  tablePosition := rfl
  tableExtent := rfl
  streamInState := by have := a.extent; have := a.heap; omega
  stateExtent := a.valid

theorem Arena.connection_result (a : Arena l base n start) :
    ConnAt.result (word ConnAt.tableOffset) (word l.owner) = word l.conn := by
  unfold ConnAt.result
  rw [a.owner_word]
  rfl

def Arena.lookup (a : Arena l base n start) (ok : i < l.streams) :
    StreamAt.Layout (word l.table) (word i) where
  stateBase := base
  stateSize := n
  connectionCount := l.connections
  streamCount := l.streams
  heapOffset := start
  stateAligned := a.aligned
  connectionsPositive := Nat.lt_of_le_of_lt (Nat.zero_le _) a.ownerBound
  connectionsBounded := a.connBound
  streamsBounded := a.streamBound
  indexInTable := by rw [(a.index_word ok).1]; exact ok
  tablePosition := a.table_word
  tableExtent := by rw [a.table_word]; exact a.extent
  heapInState := a.heap
  stateExtent := a.valid

theorem Arena.lookup_result (a : Arena l base n start) (ok : i < l.streams) :
    StreamAt.result (word l.table) (word i) = word (l.slot i) := by
  unfold StreamAt.result
  rw [a.table_word, (a.index_word ok).1]
  rfl

def Arena.reverse (a : Arena l base n start) (ok : l.index < l.streams) :
    StreamIndex.Layout (word l.table) (word l.stream) :=
  ⟨word l.index, a.lookup ok, (a.lookup_result ok).symm⟩

theorem Arena.reverse_result (a : Arena l base n start) (ok : l.index < l.streams) :
    StreamIndex.result (word l.table) (word l.stream) = word l.index :=
  StreamIndex.inverse (a.reverse ok)

theorem Arena.slot_word (a : Arena l base n start) (ok : i < l.streams) :
    (word (l.slot i)).toNat = l.slot i := by
  have := a.toBounds.slot_fit ok
  have := a.heap
  have := a.valid
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end Quic.StreamFree
