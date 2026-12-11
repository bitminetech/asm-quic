import Proofs.Baseline
import Reference.QuicOnAck

namespace Quic.OnAck

open Quic.Baseline (Region)

abbrev Read := Word → Word

def rangeStride : Nat := 16
def recordStride : Nat := 128
def historyStride : Nat := 24
def ringTrailerSize : Nat := 24

structure Regions where
  ranges : Region
  ring : Region
  history : Region
  stack : Region
  connection : Region
  clock : Region

def Regions.all (r : Regions) : List Region :=
  [r.ranges, r.ring, r.history, r.stack, r.connection, r.clock]

/-- The allocator and caller establish these extents independently of all
counts and offsets loaded from the connection or trailer. -/
structure Layout (r : Regions) where
  rangeCount : Nat
  ringAllocated : Bool
  ringCapacity : Nat
  ringCount : Nat
  ringHead : Nat
  historyCount : Nat
  historyCapacity : Nat
  allAligned : ∀ region ∈ r.all, region.base.toNat % 8 = 0
  allValid : ∀ region ∈ r.all, region.Valid
  disjoint : r.all.Pairwise Region.Disjoint
  rangesFit : rangeCount * rangeStride ≤ r.ranges.size
  ringAllocation : ringCount ≠ 0 → ringAllocated = true
  ringFits : ringAllocated = true → ringCapacity * recordStride + ringTrailerSize ≤ r.ring.size
  ringCountFits : ringCount ≤ ringCapacity
  ringHeadFits : ringCount ≠ 0 → ringHead < ringCapacity
  historyFits : historyCapacity * historyStride ≤ r.history.size
  historyCountFits : historyCount ≤ historyCapacity
  connectionFits : 0x9d8 ≤ r.connection.size
  clockFits : 8 ≤ r.clock.size

def PhysicalSlot (head capacity index : Nat) : Nat :=
  if head + index < capacity then head + index else head + index - capacity

def regionWord (region : Region) (offset : Nat) (read : Read) : Word :=
  read (region.base + BitVec.ofNat 64 offset)

def decodeRange (read : Read) (region : Region) (i : Nat) : Range :=
  ⟨(regionWord region (rangeStride * i) read).toNat,
    (regionWord region (rangeStride * i + 8) read).toNat⟩

def decodeHistory (read : Read) (region : Region) (i : Nat) : DetectLoss.HistoryEntry :=
  let offset := historyStride * i
  let info := regionWord region (offset + 16) read
  ⟨(info &&& 3).toNat, (regionWord region offset read).toNat,
    (regionWord region (offset + 8) read).toNat, info.getLsbD 2⟩

def ackBatchMask : Word := 0x08000000

def markBatch (info : Word) : Word :=
  if info.getLsbD 26 then info ||| ackBatchMask else info

def clearBatch (info : Word) : Word := info &&& ~~~ackBatchMask

def markHistory (info : Word) : Word := info ||| 4

/-- User data, packet plaintext, and keys are secret. All footprints and
control choices here use public recovery metadata. This excludes physical
microarchitectural timing beyond the pinned ISA observation models. -/
structure PublicInput where
  now : Nat
  ack : Ack
  sent : List SentPacket
  history : List DetectLoss.HistoryEntry
  role : Bool
  confirmed : Bool
  underused : Bool
  rangeExtent : Nat
  outstandingExtent : Nat
  historyExtent : Nat

end Quic.OnAck
