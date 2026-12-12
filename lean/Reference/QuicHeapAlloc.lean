import EthLib.Base.ByteOrder

namespace Quic.HeapAlloc

abbrev Bytes := Nat → UInt8

/-- The state header and heap encoding at asm-quic
    a68c538af15739ed52b7bf5d74852c918cf6937e, include/state.inc. -/
def heapOffsetField : Nat := 944
def heapSizeField : Nat := 952
def heapUsedField : Nat := 960
def headField (order : Nat) : Nat := 968 + order * 8
def fixedBytes : Nat := 1480
def minimumOrder : Nat := 6
def headerBytes : Nat := 16
def noBlock : Nat := 2 ^ 64 - 1

def readLE (mem : Bytes) (base width : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun j : Fin width => mem (base + j.val))

structure Write where
  offset : Nat
  width : Nat
  value : Nat
  deriving DecidableEq

def Write.apply (w : Write) (mem : Bytes) : Bytes := fun address =>
  if w.offset ≤ address ∧ address < w.offset + w.width then
    (EthLib.Base.ByteOrder.toLE w.width w.value).getD (address - w.offset) 0
  else mem address

def blockBytes (order : Nat) : Nat := 2 ^ order

structure Block where
  offset : Nat
  order : Nat
  free : Bool
  deriving DecidableEq

def Block.covers (b : Block) (offset : Nat) : Prop :=
  b.offset ≤ offset ∧ offset < b.offset + blockBytes b.order

def link (offset : Option Nat) : Nat := offset.getD noBlock

/-- The caller supplies the full independently accessible state extent.
    Every heap byte belongs to exactly one block. The free lists encode
    exactly the free blocks in the partition, in their current list order. -/
structure Heap (mem : Bytes) (extent : Nat) where
  start : Nat
  top : Nat
  blocks : List Block
  freeList : Nat → List Nat
  sizeWord : readLE mem 0 8 = extent
  startWord : readLE mem heapOffsetField 8 = start
  size : readLE mem heapSizeField 8 = blockBytes top
  minimum : minimumOrder ≤ top
  maximum : top < 64
  startAligned : start % 8 = 0
  containsHeap : fixedBytes ≤ start ∧ start + blockBytes top ≤ extent
  uniqueBlock : blocks.Nodup
  complete : ∀ offset < blockBytes top, ∃ b, b ∈ blocks ∧ b.covers offset ∧
    ∀ other ∈ blocks, other.covers offset → other = b
  headers : ∀ b ∈ blocks,
    minimumOrder ≤ b.order ∧ b.order ≤ top ∧
    b.offset % blockBytes b.order = 0 ∧ b.offset + blockBytes b.order ≤ blockBytes top ∧
    readLE mem (start + b.offset) 4 = b.order ∧
    readLE mem (start + b.offset + 4) 4 = (if b.free then 1 else 0)
  used : readLE mem heapUsedField 8 =
    (blocks.filterMap fun b => if b.free then none else some (blockBytes b.order)).sum
  listed : ∀ order,
    (freeList order).Nodup ∧
    (∀ b ∈ blocks, b.free = true → b.order = order → b.offset ∈ freeList order) ∧
    (∀ offset ∈ freeList order, ⟨offset, order, true⟩ ∈ blocks)
  heads : ∀ order < 64, readLE mem (headField order) 8 = link (freeList order).head?
  links : ∀ order index offset, (freeList order)[index]? = some offset →
    readLE mem (start + offset + 8) 8 = link (freeList order)[index + 1]? ∧
    readLE mem (start + offset + 16) 8 =
      link (if index = 0 then none else (freeList order)[index - 1]?)

def orders : List Nat := (List.range 58).map (· + minimumOrder)

/-- A mathematical size comparison handles every u64 request,
    including requests whose header-addition would overflow a u64. -/
def requestedOrder (requested : Nat) : Option Nat :=
  orders.find? fun order => requested + headerBytes ≤ blockBytes order

def select (mem : Bytes) (size requested : Nat) : Option (Nat × Nat × Nat) := do
  let want ← requestedOrder requested
  let order ← orders.find? fun order =>
    want ≤ order ∧ blockBytes order ≤ size ∧ readLE mem (headField order) 8 ≠ noBlock
  pure (want, order, readLE mem (headField order) 8)

structure Result where
  payload : Nat
  writes : List Write
  deriving DecidableEq

def result (mem : Bytes) (requested : Nat) : Result :=
  match select mem (readLE mem heapSizeField 8) requested with
  | none => ⟨0, []⟩
  | some (want, order, offset) =>
    let start := readLE mem heapOffsetField 8
    let next := readLE mem (start + offset + 8) 8
    let unlink : List Write :=
      ⟨headField order, 8, next⟩ ::
        (if next = noBlock then [] else [⟨start + next + 16, 8, noBlock⟩])
    let split := ((List.range (order - want)).map (· + want)).reverse.flatMap fun k =>
      let upper := offset + blockBytes k
      [⟨start + upper, 4, k⟩, ⟨start + upper + 4, 4, 1⟩,
       ⟨start + upper + 8, 8, noBlock⟩, ⟨start + upper + 16, 8, noBlock⟩,
       ⟨headField k, 8, upper⟩]
    ⟨start + offset + headerBytes,
      unlink ++ split ++
        [⟨start + offset, 4, want⟩, ⟨start + offset + 4, 4, 0⟩,
         ⟨heapUsedField, 8, readLE mem heapUsedField 8 + blockBytes want⟩]⟩

def Result.after (r : Result) (mem : Bytes) : Bytes :=
  r.writes.foldl (fun bytes write => write.apply bytes) mem

end Quic.HeapAlloc
