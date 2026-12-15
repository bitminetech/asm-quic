import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveSaved
import Proofs.QuicHistoryReserveBaseline

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Bytes readLE Write)

structure Span (d : Data p) (i n : Nat) : Prop where
  fit : i + n ≤ d.b.extent
  aligned : i % 8 = 0

variable {i n j dest : Nat}

theorem Span.part (h : Span d i n) (k : Nat) (fit : k+w ≤ n) (eq : k % 8 = 0) :
    Span d (i+k) w := by
  obtain ⟨a,b⟩ := h
  exact ⟨by omega,by omega⟩

theorem Span.take (h : Span d i n) (fit : w ≤ n) : Span d i w :=
  ⟨Nat.le_trans (Nat.add_le_add_left fit _) h.fit,h.aligned⟩

theorem Span.access (h : Span d i n) (pos : 0 < n) :
    inside d.b.ram (Offset d.b.state i) n :=
  inside_offset d.valid.state h.fit pos

theorem Span.nat (h : Span d i n) (pos : 0 < n) :
    (Offset d.b.state i).toNat = d.b.state.toNat + i :=
  offset_nat d.valid.state h.fit pos

theorem Span.even (h : Span d i n) (pos : 0 < n) :
    (Offset d.b.state i).toNat % 8 = 0 := by
  rw [h.nat pos]
  have := d.valid.aligned.1
  have := h.aligned
  omega

theorem Span.bound (h : Span d i n) (pos : 0 < n) :
    (Offset d.b.state i).toNat + n ≤ 2^64 :=
  Nat.le_trans (h.access pos).2 d.valid.state

theorem offPlus (x : Address) (i j : Nat) : Offset (Offset x i) j = Offset x (i+j) := by
  simp only [Offset,BitVec.ofNat_add,BitVec.add_assoc]

def word (data : Bytes) (i : Nat) := BitVec.ofNat 64 (readLE data i 8)

theorem wordNat (data : Bytes) (i : Nat) : (word data i).toNat = readLE data i 8 := by
  unfold word
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show readLE data i 8 < 2^64 from StreamDropRx.readLE_bound data i 8)]

structure Iteration (d : Data p) (dest i : Nat) (data next : Bytes) : Prop where
  src : Span d (d.key.g.source + 24*i) 24
  dst : Span d (dest + 24*i) 24
  positive : BitVec.ofNat 64 (d.key.g.count - i) ≠ 0
  dec : BitVec.ofNat 64 (d.key.g.count - i) - 1 = BitVec.ofNat 64 (d.key.g.count - (i+1))
  step : copyStep data (d.key.g.source + 24*i) (dest + 24*i) = next

theorem iteration {data : Bytes} (plan : CopyPlan d.a data dest) (hi : i < (retained d.a).length) :
    Iteration d dest i (progress d.a data dest (24*i)) (progress d.a data dest (24*(i+1))) := by
  have count : d.key.g.count = (retained d.a).length := (scanCount d.l).1
  have src : d.key.g.source = keptStart d.a :=
    (scanCount d.l).2 (by change d.key.g.count ≠ 0;omega)
  have lt := countBound d.l
  have size := d.valid.size
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [src]
    have := plan.source
    have := oldAligned d.l.resources
    exact ⟨by omega,by unfold keptStart;omega⟩
  · have := plan.within
    have := plan.aligned
    exact ⟨by omega,by omega⟩
  · intro zero
    have z := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
    change d.key.g.count-i = 0 at z
    omega
  · rw [show d.key.g.count-i = d.key.g.count-(i+1)+1 by omega,BitVec.ofNat_add]
    bv_omega
  · rw [src];exact plan.advance hi

end Quic.HistoryReserve.Registered
