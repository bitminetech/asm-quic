import Expected.QuicOnLossTimerPost

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.SetLossTimer (Space)
open Quic.CryptoUnacked (address frameOffset packedOffset)

def SentRing.slot (r : SentRing) (p : Buffers) (j : Nat) :=
  address (address p.state r.base) (128 * ((r.head + j) % r.capacity))

def SentRing.record (r : SentRing) (j : Nat) :=
  r.slots ((r.head + j) % r.capacity)

def spaceByte (q : Space) := UInt8.ofNat q.id.toNat

/-- Decoded occupied ring at timer entry. Dead slots and unrelated packet
    spaces impose no requirements on the contents of their frame arrays. -/
structure SentInput (p : Buffers) (m : Bytes) (q : Space) (r : SentRing) : Prop where
  bound : r.count ≤ r.capacity
  limit : r.capacity ≤ 131071
  head : 0 < r.count → r.head < r.capacity
  aligned : 0 < r.count → r.base % 8 = 0
  fits : 0 < r.count → r.base + r.capacity * 128 ≤ p.extent
  afterTable : 0 < r.count → p.conn + 2520 ≤ r.base
  countWord : atWord m (address p.connection 2216) = BitVec.ofNat 64 r.count
  offsetWord : 0 < r.count → atWord m (address p.connection 2192) = BitVec.ofNat 64 r.base
  capacityWord : 0 < r.count → atWord m (address p.connection 2200) = BitVec.ofNat 64 r.capacity
  headWord : 0 < r.count → atWord m (address p.connection 2208) = BitVec.ofNat 64 r.head
  live : ∀ j < r.count,
    (m (address (r.slot p j) 19).toNat).toBitVec.getLsbD 0 = (r.record j).live
  space : ∀ j < r.count, (r.record j).live = true →
    m (address (r.slot p j) 18).toNat = (r.record j).space
  frames : ∀ j < r.count, (r.record j).live = true → (r.record j).space = spaceByte q →
    (r.record j).frames.length ≤ 6 ∧
    m (address (r.slot p j) 20).toNat = UInt8.ofNat (r.record j).frames.length
  kind : ∀ j < r.count, (r.record j).live = true → (r.record j).space = spaceByte q →
    ∀ i (hi : i < (r.record j).frames.length),
      m (address (r.slot p j) (frameOffset i)).toNat = ((r.record j).frames[i]).kind
  packed : ∀ j < r.count, (r.record j).live = true → (r.record j).space = spaceByte q →
    ∀ i (hi : i < (r.record j).frames.length), ((r.record j).frames[i]).kind = 1 →
      atWord m (address (r.slot p j) (packedOffset i)) =
        ((r.record j).frames[i]).offsetAndLength.toBitVec

end Quic.OnLossTimer.Registered
