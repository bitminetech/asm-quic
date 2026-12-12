import EthLib.Base.ByteOrder
import Reference.QuicRangesRemove
import Reference.QuicCrxTouches

namespace Quic.RangesAdd

abbrev ByteMemory := RangesRemove.ByteMemory
abbrev Interval := Reference.CrxTouches.Interval

open EthLib.Base.ByteOrder

structure Request where
  incoming : Interval
  capacity : Nat

def readWord (memory : ByteMemory) (address : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (ofLE (Vector.ofFn fun i : Fin 8 => memory (address + i.val)))

def requestAt (memory : ByteMemory) (address : Nat) : Request :=
  ⟨⟨readWord memory address, readWord memory (address + 8)⟩,
    (readWord memory (address + 16)).toNat⟩

def entryAt (memory : ByteMemory) (address : Nat) : Interval :=
  ⟨readWord memory address, readWord memory (address + 8)⟩

def active (memory : ByteMemory) (base : Nat) : List Interval :=
  (List.range (RangesRemove.count memory base)).map fun i =>
    entryAt memory (RangesRemove.slotAddress base i)

/-- The list is ordered and already coalesced. Zero-length entries are
    permitted for the sending side's FIN bookkeeping. -/
def wellFormed (entries : List Interval) : Prop :=
  (∀ r ∈ entries, r.start ≤ r.stop) ∧
  entries.Pairwise (fun a b => a.stop < b.start)

/-- A splice replaces the half-open sequence of slots [first, past) by one entry. -/
structure Splice where
  first : Nat
  past : Nat
  interval : Interval

def hull (a b : Interval) : Interval :=
  ⟨if a.start ≤ b.start then a.start else b.start,
    if a.stop ≤ b.stop then b.stop else a.stop⟩

def exactSplice (entries : List Interval) (incoming : Interval) : Splice :=
  let earlier := entries.takeWhile (fun r => r.stop < incoming.start)
  let touching := (entries.drop earlier.length).takeWhile
    (fun r => r.start ≤ incoming.stop)
  ⟨earlier.length, earlier.length + touching.length, touching.foldl hull incoming⟩

def Splice.apply (splice : Splice) (entries : List Interval) : List Interval :=
  entries.take splice.first ++ [splice.interval] ++ entries.drop splice.past

/-- A full loss list can retransmit the intervening gap. The suffix through
    the old final entry becomes a single interval. -/
def coverLossGap (entries : List Interval) (insertion : Splice) : Splice :=
  match entries.getLast? with
  | none => insertion
  | some last =>
    ⟨min insertion.first (entries.length - 1), entries.length,
      hull insertion.interval last⟩

/-- The vacated tail retains the words left by stable deletion. When multiple
    adjacent entries are deleted the previous last slot fills the old tail. -/
def Splice.byteAfter (splice : Splice) (memory : ByteMemory)
    (base count address : Nat) : UInt8 :=
  let newCount := count + splice.first + 1 - splice.past
  let start := RangesRemove.slotAddress base splice.first
  if address = base then UInt8.ofNat newCount
  else if address < start then memory address
  else if address < start + 8 then
    (toLE 8 splice.interval.start.toNat).getD (address - start) 0
  else if address < start + 16 then
    (toLE 8 splice.interval.stop.toNat).getD (address - start - 8) 0
  else if address < RangesRemove.slotAddress base (max count newCount) then
    let offset := address - base - 8
    let slot := offset / 16
    let source := if splice.past = splice.first then slot - 1
      else min (slot + (splice.past - splice.first - 1)) (count - 1)
    memory (RangesRemove.slotAddress base source + offset % 16)
  else memory address

/-- Determine whether an exact splice fits, or the loss-list suffix may be widened. -/
def plan (entries : List Interval) (request : Request) : UInt64 × Option Splice :=
  if (request.capacity ≠ 4 ∧ request.capacity ≠ 6) ∨
      request.capacity < entries.length ∨ request.incoming.stop < request.incoming.start then
    (2, none)
  else
    let exact := exactSplice entries request.incoming
    if exact.first < exact.past ∨ entries.length < request.capacity then
      (0, some exact)
    else if request.capacity = 4 then
      (0, some (coverLossGap entries exact))
    else
      (1, none)

/-- Invalid requests and exact ACK splices that need a seventh entry leave every byte unchanged. -/
def reference (memory : ByteMemory) (base requestAddress : Nat) : UInt64 × ByteMemory :=
  let (status, splice) := plan (active memory base) (requestAt memory requestAddress)
  (status, match splice with
    | none => memory
    | some splice => splice.byteAfter memory base (RangesRemove.count memory base))

end Quic.RangesAdd
