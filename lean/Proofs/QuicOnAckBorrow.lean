import Proofs.QuicOnAckKeepAck
import Proofs.QuicOnAckRound
import Proofs.QuicDetectLossProtect

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.DetectLoss.Registered (Ring)
open Quic.RecordGone.Registered (FrameData)
open Quic.RefAcked (lookup)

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

variable {m : Bytes} {n base size i : Nat} {ps : List Nat} {h : Heap m n}
  {r : Ring} {b : Buffers}

theorem Loaned.byte (loan : Loaned h ps base size) (lo : base ≤ i) (hi : i < base+size) :
    h.start ≤ i ∧ Held h ps i := by
  obtain ⟨block,pick,apart,fit⟩ := loan
  obtain ⟨member,busy,addr⟩ := allocatedBlock_spec pick
  have ptr := addr
  unfold payloadOffset at ptr
  refine ⟨by omega,.inr (.inr ⟨block,member,busy,addr ▸ apart,by omega,by omega⟩)⟩

theorem RingLoan.byte (loan : RingLoan h ps r) (hit : RingByte r i) :
    h.start ≤ i ∧ Held h ps i := by
  rcases hit with ⟨lo,hi⟩|⟨lo,hi⟩
  · unfold Ring.trailer at hi
    exact loan.records.byte lo (by omega)
  exact (loan.history (by omega)).byte lo hi

variable {f : RecordGone.FrameCall} {c : RecordGone.Registered.Buffers}

theorem frameSlot (d : FrameData c m f) (conn : f.connection = b.conn)
    (fit : f.reference < 2^64) (live : lookup m f.reference ≠ 0) :
    b.conn + 2520 ≤ (lookup m f.reference).toNat ∧
    (lookup m f.reference).toNat + 352 ≤ d.heap.start := by
  have addr : f.lost.ref.toNat = f.reference := Nat.mod_eq_of_lt fit
  have sel := DetectLoss.Registered.selection d (by rw [addr];exact live)
  rw [conn,addr,d.boundary] at sel
  exact sel

theorem frameByte (d : FrameData c m f) (conn : f.connection = b.conn)
    (fit : f.reference < 2^64) (live : lookup m f.reference ≠ 0)
    (loan : RingLoan d.heap ps r) (hit : RecoveryByte b r i) :
    (i < (lookup m f.reference).toNat+8 ∨ (lookup m f.reference).toNat+352 ≤ i) ∧
      Held d.heap ps i := by
  obtain ⟨start,stop⟩ := frameSlot d conn fit live
  have fixed : 1480 ≤ b.conn := by
    rw [← conn,d.connection]
    unfold ConnAt.slotOffset ConnAt.tableOffset
    omega
  rcases hit with header|data|ring
  · exact ⟨.inl (by omega),.inl header⟩
  · exact ⟨.inl (by omega),.inr (.inl ⟨by change 1480 ≤ i;omega,by omega⟩)⟩
  obtain ⟨heap,owned⟩ := loan.byte ring
  exact ⟨.inr (by omega),owned⟩

end Quic.OnAck.Registered
