import Expected.QuicDetectLossDecisions
import Expected.QuicDetectLossStorage
import Expected.QuicOnAckRound

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock)
open Quic.DetectLoss.Registered (Ring)
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

/-- Ring and history bytes are borrowed independently of every stream queue. -/
def RingByte (r : Ring) (j : Nat) :=
  (r.base ≤ j ∧ j < r.trailer+24) ∨
  (r.historyBase ≤ j ∧ j < r.historyBase+24*r.historyCapacity)

def RecoveryByte (b : Buffers) (r : Ring) (j : Nat) :=
  j < 960 ∨ (b.conn ≤ j ∧ j < b.conn+2520) ∨ RingByte r j

def Loaned {m : Bytes} {n : Nat} (h : Heap m n) (ps : List Nat) (base size : Nat) :=
  ∃ block, allocatedBlock h base = some block ∧ base ∉ ps ∧
    base+size ≤ h.start+block.offset+HeapAlloc.blockBytes block.order

structure RingLoan {m : Bytes} {n : Nat} (h : Heap m n) (ps : List Nat) (r : Ring) : Prop where
  records : Loaned h ps r.base (128*r.capacity+24)
  history : 0 < r.historyCapacity → Loaned h ps r.historyBase (24*r.historyCapacity)

variable {m : Bytes} {n base size i : Nat} {ps : List Nat} {h : Heap m n} {r : Ring} {b : Buffers}

end Quic.OnAck.Registered
