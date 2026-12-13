import Proofs.Baseline
import Reference.QuicConnFindODCID

namespace Quic.ConnFindODCID.Registered

open Quic.Baseline EthLib.Base.ByteOrder

structure Buffers where
  cid : Word
  socket : Word
  address : Word
  node : Word
  capacity : Word
  output : Word

/-- Independent caller grants for the variable-size argument extents. -/
structure Extents where
  cid : Nat
  node : Nat

structure Read (memory : Type) where
  byte : memory → Word → BitVec 8

def Read.bytes (r : Read memory) (m : memory) (a : Word) (n : Nat) : Bytes n :=
  Vector.ofFn fun i => UInt8.ofBitVec (r.byte m (a + BitVec.ofNat 64 i.val))

def Read.number (r : Read memory) (m : memory) (a : Word) (n : Nat) : Nat :=
  ofLE (r.bytes m a n)

def Read.word (r : Read memory) (m : memory) (a : Word) : Word :=
  BitVec.ofNat 64 (r.number m a 8)

def Read.cid (r : Read memory) (m : memory) (a : Word) : ConnectionId :=
  ⟨r.bytes m a 8, r.bytes m (a + 8) 24⟩

def Read.query (r : Read memory) (m : memory) (b : Buffers) : Query :=
  ⟨r.cid m b.cid, r.word m b.socket, r.bytes m b.address 32⟩

def Read.slot (r : Read memory) (m : memory) (a : Word) : Slot :=
  ⟨BitVec.ofNat 32 (r.number m (a + 4) 4), r.word m (a + 16), r.word m (a + 8),
   r.word m (a + 32), r.bytes m (a + 40) 32, r.cid m (a + 232)⟩

def Read.capacity (r : Read memory) (m : memory) (b : Buffers) : Nat :=
  r.number m b.capacity 8

def Read.table (r : Read memory) (m : memory) (b : Buffers) : Nat :=
  r.number m (b.node + 912) 8

def Read.count (r : Read memory) (m : memory) (b : Buffers) : Nat :=
  r.number m (b.node + 920) 8

def slotAddress (b : Buffers) (table i : Nat) : Word :=
  b.node + BitVec.ofNat 64 (ConnAt.slotOffset table i)

def Read.slots (r : Read memory) (m : memory) (b : Buffers) : List Slot :=
  (List.range (r.count m b)).map fun i => r.slot m (slotAddress b (r.table m b) i)

def Read.answer (r : Read memory) (m : memory) (b : Buffers) : Word × Option Word :=
  ConnFindODCID.result (r.capacity m b) (r.table m b) (r.query m b) (r.slots m b)

def Buffers.inputRegions (b : Buffers) (e : Extents) : List Region :=
  [⟨b.cid, e.cid⟩, ⟨b.socket, 8⟩, ⟨b.address, 32⟩, ⟨b.node, e.node⟩,
   ⟨b.capacity, 8⟩]

def Buffers.outputRegion (b : Buffers) : Region := ⟨b.output, 8⟩

structure Layout (r : Read memory) (m : memory) (b : Buffers) (e : Extents)
    (code stack : Region) : Prop where
  aligned : ∀ region ∈ b.outputRegion :: b.inputRegions e, region.base.toNat % 8 = 0
  valid : ∀ region ∈ code :: stack :: b.outputRegion :: b.inputRegions e, region.Valid
  separated : ∀ region ∈ code :: stack :: b.inputRegions e, b.outputRegion.Disjoint region
  capacity : r.capacity m b ≤ e.cid
  table : r.table m b = ConnAt.tableOffset
  count : r.count m b < 65536
  tableFits : ConnAt.slotOffset (r.table m b) (r.count m b) ≤ e.node
  canonical : ∀ i, i < r.count m b →
    let slot := r.slot m (slotAddress b (r.table m b) i)
    slot.used ≠ 0 → slot.role ≠ 0 → slot.state = 1 → slot.originalId.canonical

/-- Visit observations represent the first failed comparison. -/
inductive Check where
  | unused | client | state | socket | length | id0 | id1 | id2
  | address0 | address1 | address2 | address3 | hit
  deriving DecidableEq, Repr

def chunk (data : Bytes n) (i : Nat) (h : i * 8 + 8 ≤ n) : Bytes 8 :=
  Vector.ofFn fun j => data[i * 8 + j.val]'(by omega)

def check (q : Query) (s : Slot) : Check :=
  if s.used = 0 then .unused
  else if s.role = 0 then .client
  else if s.state ≠ 1 then .state
  else if s.socket ≠ q.socket then .socket
  else if s.originalId.length ≠ q.id.length then .length
  else if chunk s.originalId.body 0 (by decide) ≠ chunk q.id.body 0 (by decide) then .id0
  else if chunk s.originalId.body 1 (by decide) ≠ chunk q.id.body 1 (by decide) then .id1
  else if chunk s.originalId.body 2 (by decide) ≠ chunk q.id.body 2 (by decide) then .id2
  else if chunk s.address 0 (by decide) ≠ chunk q.address 0 (by decide) then .address0
  else if chunk s.address 1 (by decide) ≠ chunk q.address 1 (by decide) then .address1
  else if chunk s.address 2 (by decide) ≠ chunk q.address 2 (by decide) then .address2
  else if chunk s.address 3 (by decide) ≠ chunk q.address 3 (by decide) then .address3
  else .hit

def checks (q : Query) : List Slot → List Check
  | [] => []
  | s :: slots =>
      let c := check q s
      if c = .hit then [.hit] else c :: checks q slots

inductive Path where
  | tooSmall
  | malformed
  | lookup (checks : List Check)
  deriving DecidableEq, Repr

def Read.path (r : Read memory) (m : memory) (b : Buffers) : Path :=
  if r.capacity m b < 32 then .tooSmall
  else if (r.cid m b.cid).size > 20 then .malformed
  else .lookup (checks (r.query m b) (r.slots m b))

end Quic.ConnFindODCID.Registered
