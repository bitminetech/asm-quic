import Reference.QuicRingTidy
import EthLib.Base.ByteOrder

namespace Quic.RingTidy

abbrev ByteMemory := Nat → UInt8

def storeWord (mem : ByteMemory) (base word : Nat) : ByteMemory :=
  fun address =>
    if inside : base ≤ address ∧ address < base + 8 then
      (EthLib.Base.ByteOrder.toLE 8 word)[address - base]'(by omega)
    else mem address

def loadWord (mem : ByteMemory) (base : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 8 => mem (base + i.val))

def liveAt (mem : ByteMemory) (records i : Nat) : Bool :=
  (mem (records + recordSize * i + infoOffset + 3)).toNat.testBit 0

def memoryAfter (mem : ByteMemory) (metadata records : Nat) : ByteMemory :=
  let capacity := loadWord mem metadata
  let head := loadWord mem (metadata + 8)
  let count := loadWord mem (metadata + 16)
  let live := liveAt mem records
  storeWord (storeWord mem (metadata + 8) (nextHead live capacity head count))
    (metadata + 16) (nextCount live capacity head count)

/-- Independent leases for the fixed metadata and the record allocation.
    Extents supplied by the caller remain separate from encoded values. -/
structure Layout (metadata records : Nat) (metadataExtent recordsExtent : Nat)
    (capacity head count : Nat) : Prop where
  metadataAligned : metadata % 8 = 0
  recordsAligned : records % 8 = 0
  metadataFits : metadata + metadataExtent ≤ 2 ^ 64
  recordsFits : records + recordsExtent ≤ 2 ^ 64
  metadataRoom : 24 ≤ metadataExtent
  recordsRoom : capacity * recordSize ≤ recordsExtent
  disjoint : metadata + metadataExtent ≤ records ∨ records + recordsExtent ≤ metadata
  capacityBound : capacity ≤ maximumCapacity
  headBound : head < capacity
  countBound : count ≤ capacity

/-- A logical scan iteration advances a physical ring position and wraps
    exactly at capacity, as in the three assembly loops. -/
def advanceHead (capacity head : Nat) : Nat :=
  if head + 1 = capacity then 0 else head + 1

/-- Head, remaining count and read positions of the logical scan. -/
def scan (live : Nat → Bool) (capacity head : Nat) : Nat → Nat × Nat × List Nat
  | 0 => (head, 0, [])
  | count + 1 =>
    if live head then (head, count + 1, [head])
    else
      let (tailHead, tailCount, tailReads) := scan live capacity (advanceHead capacity head) count
      (tailHead, tailCount, head :: tailReads)

def ScanExpected : Prop :=
  ∀ (live : Nat → Bool) (capacity head count : Nat), head < capacity →
    let result := scan live capacity head count
    result.1 = nextHead live capacity head count ∧
    result.2.1 = nextCount live capacity head count ∧
    result.1 < capacity ∧
    result.2.1 ≤ count ∧
    result.2.2.length ≤ count ∧
    (∀ i ∈ result.2.2, i < capacity) ∧
    (result.2.1 = 0 ∨ live result.1 = true)

def ByteEffectsExpected : Prop :=
  ∀ (mem : ByteMemory) (metadata records metadataExtent recordsExtent : Nat)
    (_ : Layout metadata records metadataExtent recordsExtent
      (loadWord mem metadata) (loadWord mem (metadata + 8)) (loadWord mem (metadata + 16))),
    let result := scan (liveAt mem records) (loadWord mem metadata)
      (loadWord mem (metadata + 8)) (loadWord mem (metadata + 16))
    let after := memoryAfter mem metadata records
    after = storeWord (storeWord mem (metadata + 8) result.1) (metadata + 16) result.2.1 ∧
    (∀ a, a < metadata + 8 ∨ metadata + 24 ≤ a → after a = mem a) ∧
    (∀ a, records ≤ a → a < records + recordsExtent → after a = mem a) ∧
    ∀ i ∈ result.2.2, records + recordSize * i + infoOffset + 8 ≤ records + recordsExtent

end Quic.RingTidy
