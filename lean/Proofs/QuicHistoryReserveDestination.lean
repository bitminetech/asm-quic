import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveSpan

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc (Bytes)
variable {m : Bytes} {dest : Nat}

theorem wordEq {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro eq
    have h := congrArg BitVec.toNat eq
    rwa [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
  · rintro rfl;rfl

theorem pointerEq (plan : CopyPlan d.a m dest) :
    Offset d.b.state dest = Offset d.b.state d.key.g.source ↔ dest = saved d.l := by
  have a := d.l.admitted.1
  have b := plan.within
  have f : d.key.g.source + 24*(retained d.a).length ≤ d.a.bytes := scanSource d.l
  have eq := wordEq (i := dest) (j := d.key.g.source) (by omega) (by omega)
  unfold Offset
  constructor
  · intro h
    apply eq.mp
    bv_omega
  · intro h
    rw [eq.mpr h]

theorem skipCompact (plan : CopyPlan d.a m dest) (eq : dest = saved d.l) :
    compact d.a m dest = m := by
  apply plan.skip
  by_cases zero : (retained d.a).length = 0
  · exact Or.inr zero
  · exact Or.inl (eq.trans ((scanCount d.l).2 (by rw [(scanCount d.l).1];exact zero)))

theorem oldWord (d : Data p) (hd : dest < 2^64) :
    BitVec.ofNat 64 d.key.g.old = BitVec.ofNat 64 dest ↔ dest = payload d.a.historyBlock := by
  have a := d.l.admitted.1
  have b := (oldBounds d.l).1
  exact (wordEq (i := payload d.a.historyBlock) (by omega) hd).trans eq_comm

theorem trailerSpan (d : Data p) : Span d d.key.g.trailer 24 := by
  have fit := d.l.admitted.2.2.2.2.2.2.1
  have heap := d.l.admitted.2.2.1
  have tr := d.l.trailer
  have a := ownedAligned d.l.resources (x := d.a.sentBlock) List.mem_cons_self
  have eq := d.valid.size
  change Span d (d.a.sentBlock.start+16+128*d.l.cap) 24
  unfold Extent.Fits at fit heap
  exact ⟨by omega,by omega⟩

end Quic.HistoryReserve.Registered
