import Proofs.QuicOnAckAgreement
import Proofs.QuicOnAckOutside

namespace Quic.OnAck.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.StreamFree.Registered (wordAt)

namespace Batch

def Accounts (d : Batch) (b : Buffers) (m : Bytes) :=
  ∀ i row before after, Retiring b d.q d.ranges d.ring d.rows (d.marked b m) i before →
    d.rows[i]? = some row → Visit b d.q d.ranges d.ring i row before after →
    if row.newly d.q.space d.ranges then
      ∃ initial, RecordGone.Same b.extent initial (arenaBytes b (markSlot b d.ring i row before)) ∧
        ∀ j < b.extent, RecoveryByte b d.ring j →
          arenaBytes b after j = RecordGone.account initial ⟨b.conn,d.ring.slot i,true⟩ j
    else after = before

structure Accounting (d : Batch) (b : Buffers) (m : Bytes) : Prop where
  count : d.ranges.length = d.q.count.toNat
  extents : d.rows.length ≤ d.ring.capacity ∧ d.ring.capacity ≤ 131071 ∧
    d.ring.base + 128*d.ring.capacity ≤ b.extent
  separate : ∀ i j, i < j → j < d.rows.length →
    d.ring.slot i + 128 ≤ d.ring.slot j ∨ d.ring.slot j + 128 ≤ d.ring.slot i
  checkedHistory : Rows b (d.marked b m) (historyBase b (d.updated b m))
    (d.hist.map (Receipt.checked d.q.space d.ranges))
  receipts : d.ReceiptAgreement b m
  covered : d.matching = d.live.filter (fun p => d.ack.covers p.packet.space p.packet.number)
  frames : d.Accounts b m

def Published (b : Buffers) (ring : Ring) (n : Nat) (f : Address) (w out : Bytes) :=
  let grown := growthPrefix b f ring w n
  let limits := trimmed b ring n grown
  let tidy := cleaned b ring n f w
  let updated := validated b ring n f w
  wordAt out (b.connection+2208) = BitVec.ofNat 64 limits.1 ∧
  wordAt out (b.connection+2216) = BitVec.ofNat 64 limits.2 ∧
  limits.1 < ring.capacity ∧ limits.2 ≤ n ∧
  wordAt out (b.connection+2296) =
    (if peerCheck b tidy = .waiting then wordAt tidy (b.connection+2296) else 0) ∧
  wordAt out (b.connection+2304) = (SetLossTimer.RFC9002.reference (timers b updated)).2

def Commit (d : Batch) (b : Buffers) (m : Bytes) (x : DetectLoss.Expected.Input) (out : Bytes) : Prop :=
  if d.q.count = 0 then out = m else
    let z := d.evidence b m
    ∃ u, d.retired b m u ∧
      if z.flags = 0 then out = u else
        let sampled := measured b d.q z u
        if z.flags &&& 1 = 0 then
          wordAt out (b.connection+2304) = timerValue b sampled ∧
          wordAt out (b.connection+2296) = wordAt sampled (b.connection+2296)
        else ∃ w, Detected b x sampled w ∧ Published b d.ring d.rows.length (snapshot b m) w out

end Batch

def Delivery (p : Profile) (b : Buffers) (d : Batch) (x : DetectLoss.Expected.Input) (m t : Bytes) :=
  ∃ out, d.result b m x out ∧ d.Commit b m x out ∧
    ∀ v : Address, ¬ (b.scratch p).Contains v → t v.toNat = out v.toNat

end Quic.OnAck.Registered
