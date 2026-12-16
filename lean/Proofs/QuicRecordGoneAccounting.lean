import Proofs.QuicRecordGoneFields

namespace Quic.RecordGone.Registered

open Quic.Baseline (Address)
open Quic.RangesAdd (readWord)
open Quic.HeapAlloc (Write)
open Quic.StreamLost (writeWord)

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

def metadata (m : Bytes) (r : Request) : Address := readWord m (r.record+16)

def cleared (m : Bytes) (r : Request) :=
  writeWord m (r.record+16) (metadata m r &&& 0xfffffffffeffffff#64)

def subtract (a b : Address) := if b ≤ a then a - b else 0

def flightBytes (m : Bytes) (r : Request) := readWord m (flightOffset r)
def packetBytes (m : Bytes) (r : Request) := metadata m r &&& 0xffff
def inFlight (m : Bytes) (r : Request) := flag (info m r) 2
def eliciting (m : Bytes) (r : Request) := flag (info m r) 1

def afterFlight (m : Bytes) (r : Request) :=
  if inFlight m r then
    writeWord (cleared m r) (flightOffset r) (subtract (flightBytes m r) (packetBytes m r))
  else cleared m r

def numberSpace (m : Bytes) (r : Request) := spaceOffset (packetSpace (info m r))
def countWord (m : Bytes) (r : Request) := readWord m (elicitingOffset r (info m r))

theorem metadata_nat (m : Bytes) (r : Request) : (metadata m r).toNat = info m r := by
  rw [metadata,StreamAdvance.wordNat]
  unfold info RecordGone.readLE HeapAlloc.readLE
  rfl

theorem packet_nat (m : Bytes) (r : Request) :
    (packetBytes m r).toNat = packetSize (info m r) := by
  rw [packetBytes,← metadata_nat,packetSize]
  change (metadata m r &&& (BitVec.ofNat 64 (2^16-1))).toNat = _
  rw [BitVec.toNat_and]
  change (metadata m r).toNat &&& (2^16-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem sameWrite (m : Bytes) (off : Nat) (v : Address) :
    writeWord m off v = putWord m off v.toNat := by
  funext i
  unfold writeWord putWord
  split
  next hit =>
    have fit : i-off < 8 := by omega
    simp [Vector.getD, fit]
  next miss => rfl

theorem cleared_eq {m b : Bytes} {n : Nat} (entry : Entry m b n) :
    let r := request b
    cleared m r = putWord m (r.record+16) (info m r-2^24) := by
  let r := request b
  have live : flag (metadata m r).toNat 0 = true := by
    rw [metadata_nat]
    exact entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have less : info m r < 2^64 := by rw [← metadata_nat];exact BitVec.isLt _
  change cleared m r = putWord m (r.record+16) (info m r-2^24)
  rw [cleared,clear_word _ live,sameWrite,BitVec.toNat_ofNat,metadata_nat,
    Nat.mod_eq_of_lt (by omega)]

theorem account_eq {m b : Bytes} {n : Nat} (entry : Entry m b n) :
    let r := request b
    account m r = if eliciting m r then
      writeWord (afterFlight m r) (elicitingOffset r (info m r)) (subtract (countWord m r) 1)
    else afterFlight m r := by
  let r := request b
  have flight : (subtract (flightBytes m r) (packetBytes m r)).toNat =
      readLE m (flightOffset r) 8 - packetSize (info m r) := by
    rw [subtract,saturating_sub,packet_nat,flightBytes,StreamAdvance.wordNat]
    unfold RecordGone.readLE HeapAlloc.readLE
    rfl
  have count : (subtract (countWord m r) 1).toNat =
      readLE m (elicitingOffset r (info m r)) 8 - 1 := by
    rw [subtract,saturating_sub,countWord,StreamAdvance.wordNat]
    unfold RecordGone.readLE HeapAlloc.readLE
    rfl
  unfold r at flight count
  dsimp only [account,afterFlight,inFlight,eliciting]
  simp only [sameWrite,flight,count,cleared_eq entry]

end Quic.RecordGone.Registered