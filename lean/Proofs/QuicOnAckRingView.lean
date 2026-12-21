import Proofs.QuicOnAckRecordLink
import Proofs.QuicOnAckRows
import Expected.QuicDetectLossInput

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.DetectLoss.Registered (Ring)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)

def ringCount (b : Buffers) (m : Bytes) := wordAt m (b.connection+2216)

structure RingView (b : Buffers) (m : Bytes) (r : Ring) (count : Nat) : Prop where
  base : (sent b m).toNat = r.base
  cap : (capacity b m).toNat = r.capacity
  head : (wordAt m (b.connection+2208)).toNat = r.head
  size : (ringCount b m).toNat = count
  bounded : count ≤ r.capacity
  limit : r.capacity ≤ 131071
  start : count ≠ 0 → r.head < r.capacity
  aligned : r.base % 8 = 0
  afterConn : count ≠ 0 → b.conn+2520 ≤ r.base
  fits : r.base+128*r.capacity ≤ b.extent

def slotPtr (b : Buffers) (r : Ring) (i : Nat) := b.arena + BitVec.ofNat 64 (r.slot i)

namespace RingView

variable {p : Profile} {b : Buffers} {m : Bytes} {r : Ring} {i n : Nat}

theorem index (h : RingView b m r n) (ok : i ≤ n) : (BitVec.ofNat 64 i).toNat = i := by
  have := h.bounded
  have := h.limit
  exact Nat.mod_eq_of_lt (by omega)

theorem next (i : Nat) : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) :=
  (BitVec.ofNat_add i 1).symm

theorem lookup (h : RingView b m r n) (g : Geometry p b) (ok : i < n) :
    Scannable b m (BitVec.ofNat 64 i) ∧
    (recordInput b m (BitVec.ofNat 64 i)).word = BitVec.ofNat 64 (r.slot i) := by
  have ix := h.index (Nat.le_of_lt ok)
  have base := h.base
  have cap := h.cap
  have head := h.head
  have start := h.start (by omega)
  have bound := h.bounded
  have size := h.size
  unfold sent at base
  unfold capacity at cap
  unfold ringCount at size
  refine ⟨⟨?_,by rw [ix,size];exact ok,?_⟩,?_⟩
  · dsimp only [recordInput]
    constructor <;> try rw [cap]
    · exact h.limit
    · rw [head];exact start
    · rw [ix];omega
    · rw [base];exact h.aligned
    · have := h.fits
      have := g.extent
      rw [base,Nat.mul_comm];omega
  · dsimp only [recordInput];rw [cap,size];exact bound
  · change BitVec.ofNat 64 ((wordAt m (b.connection+2192)).toNat +
      ((wordAt m (b.connection+2208)).toNat + (BitVec.ofNat 64 i).toNat) %
        (wordAt m (b.connection+2200)).toNat * 128) = _
    rw [base,head,ix,cap,Ring.slot,Nat.mul_comm 128]

theorem block (h : RingView b m r n) (g : Geometry p b) (ok : i < n) :
    Block24 b (slotPtr b r i) := by
  have := h.bounded
  have := h.fits
  have := Nat.mod_lt (r.head+i) (show 0 < r.capacity by omega)
  have fit : r.slot i + 24 ≤ b.extent := by unfold Ring.slot;omega
  refine ⟨inside_offset g.state fit (by decide),?_⟩
  have eq : (slotPtr b r i).toNat = b.arena.toNat + r.slot i :=
    offset_nat g.state fit (by decide)
  rw [eq,Ring.slot]
  have := g.aligned b.arena (by simp)
  have := h.aligned
  omega

end RingView
end Quic.OnAck.Registered
