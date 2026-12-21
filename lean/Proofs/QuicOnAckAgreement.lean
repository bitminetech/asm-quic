import Proofs.QuicOnAckBatch
import Proofs.QuicOnAckMarked
import Proofs.QuicOnAckRecordMatch

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

set_option maxRecDepth 30000
set_option maxHeartbeats 300000

def receiptState (s : State) := (s.largestAcked,s.history)

theorem removePreserves (s : State) (xs : List SentPacket) :
    receiptState (xs.foldl State.remove s) = receiptState s := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (s.remove p)

theorem growPreserves (s : State) (xs : List SentPacket) (f : Bool) :
    receiptState (xs.foldl (fun t p => t.growWindow f p) s) = receiptState s := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (s.growWindow f p)

theorem samplePreserves (s : State) (now : Nat) (a : Ack) (top : Nat) (xs : List SentPacket) :
    receiptState (s.updateRTT now a top xs).1 = receiptState s := by
  unfold State.updateRTT
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

theorem finishPreserves (s : State) (effects : List Effect) :
    receiptState (s.finish effects).state = receiptState s := by
  unfold State.finish
  split <;> rfl

theorem lossPreserves (s : State) (now : Nat) (lost : List DetectLoss.Packet) :
    receiptState (s.accountLoss now lost) = receiptState s := rfl

theorem referenceReceipts (s : State) (now : Nat) (a : Ack) (first : Range)
    (head : a.ranges.head? = some first) :
    receiptState (reference s now a).state =
      ((s.advanceLargest a.space first.largest).largestAcked,
        s.history.map fun row => { row with
          acknowledged := row.acknowledged || a.covers row.space row.number }) := by
  simp only [reference,head]
  split
  · split <;> rfl
  · rw [finishPreserves,growPreserves,lossPreserves,removePreserves]
    let t := s.advanceLargest a.space first.largest
    let updated : State := { t with history := t.history.map fun row => { row with
      acknowledged := row.acknowledged || a.covers row.space row.number } }
    let fresh := updated.sent.filter fun p => a.covers p.packet.space p.packet.number
    change receiptState (((fresh.foldl State.remove updated).updateRTT now a first.largest fresh).1) = _
    rw [samplePreserves,removePreserves];rfl

namespace Batch
def ack (d : Batch) : Ack := ⟨d.q.space.toNat,d.ranges,d.q.delay⟩
def retained (d : Batch) := d.hist.map Receipt.retained
def live (d : Batch) := (d.rows.filter Receipt.occupied).map Receipt.packet
def matching (d : Batch) := (d.rows.filter fun r => r.newly d.q.space d.ranges).map Receipt.packet
def markedHistory (d : Batch) :=
  (d.hist.map (Receipt.checked d.q.space d.ranges)).map (fun row => row.retained.row)

def ReceiptAgreement (d : Batch) (b : Buffers) (m : Bytes) :=
  ∀ (s : State) (now : Nat) (first : Range), d.ranges.head? = some first →
    first.largest < 2^62 → s.largestAcked d.q.space.toNat = optional (prior b m d.k) →
    let after := (process s now d.ack d.retained).state
    optional (prior b (d.updated b m) d.k) = after.largestAcked d.q.space.toNat ∧
    d.markedHistory = after.history

variable {p : Profile} {d : Batch} {m : Bytes} {b : Buffers} {x : DetectLoss.Expected.Input}

theorem Storage.receipts (h : d.Storage p b m x) : d.ReceiptAgreement b m := by
  intro s now first head bound old
  have top : (largest b m).toNat = first.largest := by
    have pairs := h.pairs
    generalize d.ranges = rs at pairs head
    cases pairs with
    | nil => contradiction
    | cons data rest =>
      cases Option.some.inj head
      simpa [largest,pair] using data.high
  have facts := referenceReceipts (withReceipts s d.ack d.retained) now d.ack first head
  have advance := congrArg (fun pair => pair.1 d.q.space.toNat) facts
  have history := congrArg Prod.snd facts
  refine ⟨?_,?_⟩
  · refine Eq.trans ?_ advance.symm
    have le : (largest b m).toNat < 2^62 := by rw [top];exact bound
    have step := decisionLargest (q := d.q) (k := d.k) (b := b) (m := m) s old le
    rw [top] at step
    exact step
  · refine Eq.trans ?_ history.symm
    simpa only [markedHistory,withReceipts,retained,List.map_map,Function.comp_def,ack] using
      Receipt.checkedRows d.hist d.q.space d.q.delay d.ranges

theorem matchingFilter (d : Batch) :
    d.matching = d.live.filter (fun p => d.ack.covers p.packet.space p.packet.number) :=
  Receipt.newly_filter _ _ _ _

end Batch
end Quic.OnAck.Registered
