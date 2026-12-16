import Expected.QuicDetectLossDecisions
import Expected.QuicDetectLossKids
import Expected.QuicDetectLossStorage
import Expected.QuicRecordGonePublic
import Expected.QuicCCLostContract
import Expected.QuicPersistentCongestionTrace

namespace Quic.DetectLoss.Registered

open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

structure TimingAgrees (x y : Expected.Input) : Prop where
  smooth : (smoothW x).toNat < (latestW x).toNat ↔ (smoothW y).toNat < (latestW y).toNat
  overflow : (scaledW x).toNat < (maxW x).toNat ↔ (scaledW y).toNat < (maxW y).toNat
  floor : (1000 : Word).toNat < (scaledW x).toNat ↔ (1000 : Word).toNat < (scaledW y).toNat
  clock : (delayW x).toNat ≤ (clockW x).toNat ↔ (delayW y).toNat ≤ (clockW y).toNat
  sentinel : cutoffW x = unset ↔ cutoffW y = unset

/-- Only the processed prefix and the stopping test are observable.
    Packet numbers and the unvisited suffix contents are excluded. -/
inductive PairRows (u v : Nat) : List HistoryEntry → List HistoryEntry → Prop where
  | nil : PairRows u v [] []
  | stop {r s : HistoryEntry} {rs ss : List HistoryEntry}
      (left : u ≤ r.timeSent) (right : v ≤ s.timeSent)
      (remaining : rs.length = ss.length) : PairRows u v (r::rs) (s::ss)
  | step {r s : HistoryEntry} {rs ss} (left : ¬ u ≤ r.timeSent) (right : ¬ v ≤ s.timeSent)
      (ack : r.acknowledged = s.acknowledged) (tail : PairRows u v rs ss) :
      PairRows u v (r::rs) (s::ss)

def keepsBest (st : SpanSweep) :=
  (lastW (some st) - earliestW (some st)).toNat ≤ (bestW (some st)).toNat

structure SweepAgrees (q r : List HistoryEntry × Option SpanSweep) (u v : Nat) : Prop where
  rows : PairRows u v q.1 r.1
  first : earliestW q.2 = 0 ↔ earliestW r.2 = 0
  clean : BitVec.ofNat 64 (crossed q.1 u) = 0 ↔ BitVec.ofNat 64 (crossed r.1 v) = 0
  same : BitVec.ofNat 64 (crossed q.1 u) = lastW q.2 ↔ BitVec.ofNat 64 (crossed r.1 v) = lastW r.2
  best : keepsBest (stagedSpan q.2 (crossed q.1 u) u) ↔ keepsBest (stagedSpan r.2 (crossed r.1 v) v)

def stamp (p : Packet) := BitVec.ofNat 64 p.timeSent
def due (x : Expected.Input) (p : Packet) := stamp p + delayW x

structure PacketAgrees (x y : Expected.Input) (i m n : Nat) (p q : Packet) : Prop where
  space : p.space ≠ x.space ↔ q.space ≠ y.space
  newer : m < p.number ↔ n < q.number
  select : eligible x.space m p = eligible y.space n q
  gap : 3 ≤ (BitVec.ofNat 64 m - BitVec.ofNat 64 p.number).toNat ↔
    3 ≤ (BitVec.ofNat 64 n - BitVec.ofNat 64 q.number).toNat
  lost : clearSlot x p = clearSlot y q
  overflow : (due x p).toNat < (stamp p).toNat ↔ (due y q).toNat < (stamp q).toNat
  pending : (deadlineW x i).toNat ≤ (due x p).toNat ↔ (deadlineW y i).toNat ≤ (due y q).toNat
  flight : p.inFlight = q.inFlight
  latest : (stamp p).toNat ≤ (latestLossW x i).toNat ↔ (stamp q).toNat ≤ (latestLossW y i).toNat
  elicits : p.ackEliciting = q.ackEliciting
  sample : x.firstRTT.any (· < p.timeSent) = y.firstRTT.any (· < q.timeSent)
  sweep : clearSlot x p = true → p.ackEliciting ≠ false → x.firstRTT.any (· < p.timeSent) ≠ false →
    SweepAgrees (prefixCursor x i) (prefixCursor y i) p.timeSent q.timeSent

structure SlotAgrees (x y : Expected.Input) (i m n : Nat) (u v : Expected.Slot) : Prop where
  offset : u.offset = v.offset
  live : u.live = none ↔ v.live = none
  packet : ∀ {p q}, u.live = some p → v.live = some q → PacketAgrees x y i m n p q

variable {p q : Buffers} {mem other : Bytes}

def retirementLayout (pr : Profile) (p : Buffers) : RecordGone.Registered.Buffers :=
  ⟨p.entry + BitVec.ofNat 64 (Site.retire.target pr),p.state,p.work pr,p.childSP pr,
    p.entry + BitVec.ofNat 64 (Site.retire.resume pr),p.extent⟩

def AtRetirement (pr : Profile) (a : Input mem p) (i : Nat) (orig : Bytes)
    (b : RecordGone.Registered.Buffers) : Prop :=
  b = retirementLayout pr p ∧
  Progress p.extent a.c a.x (stateBytes mem p) i (RecordGone.Registered.stateBytes orig b) ∧
  ∃ item, a.x.occupied[i]? = some item ∧ retireSlot a.x item = true ∧
    RecordGone.request (RecordGone.Registered.requestBytes orig b) = ⟨a.c,item.offset,false⟩

def Scanned (a : Input mem p) (m : Bytes) :=
  Progress p.extent a.c a.x (stateBytes mem p) a.x.occupied.length m

def AfterCC (a : Input mem p) (m : Bytes) :=
  ∃ scanned, Scanned a scanned ∧ CongestionEffect p.extent a.c a.x scanned m

/-- Disclosure is specified on the logical input and the reference prefixes
    at which each child is invoked. No machine execution is an input. -/
structure Agrees (pr : Profile) (a : Input mem p) (b : Input other q) : Prop where
  layout : p = q
  conn : a.c = b.c
  space : a.x.space = b.x.space
  absent : a.x.largestAcked = none ↔ b.x.largestAcked = none
  count : a.x.occupied.length = b.x.occupied.length
  timing : TimingAgrees a.x b.x
  trailer : a.ring.trailer = b.ring.trailer
  base : a.ring.historyBase = b.ring.historyBase
  size : a.x.history.length = b.x.history.length
  slots : ∀ {i m n u v}, a.x.largestAcked = some m → b.x.largestAcked = some n →
    a.x.occupied[i]? = some u → b.x.occupied[i]? = some v → SlotAgrees a.x b.x i m n u v
  retire : ∀ {i orig buf orig' buf'}, AtRetirement pr a i orig buf → AtRetirement pr b i orig' buf' →
    RecordGone.Registered.Agrees pr orig buf orig' buf'
  skipCC : lastLoss a.x = 0 ↔ lastLoss b.x = 0
  skipPC : span a.x = 0 ↔ span b.x = 0
  cc : ∀ {s t}, Scanned a s → Scanned b t →
    CCLost.Registered.PublicDecisions (congestion s a.c) (congestion t b.c)
      (BitVec.ofNat 64 (lastLoss a.x)) (BitVec.ofNat 64 (lastLoss b.x))
  pc : ∀ {s t}, AfterCC a s → AfterCC b t →
    PersistentCongestion.controls (recovery s a.c) (BitVec.ofNat 64 (span a.x)) =
    PersistentCongestion.controls (recovery t b.c) (BitVec.ofNat 64 (span b.x))

end Quic.DetectLoss.Registered
