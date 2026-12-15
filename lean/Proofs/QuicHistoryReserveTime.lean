import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveTestCount

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc

variable {i t : Nat}

theorem timeLength (d : Data p) : d.key.g.times.length = d.a.history.entries.length :=
  List.length_map Entry.time

theorem timeBound (d : Data p) : d.key.g.times.length ≤ 2^40 := by
  rw [timeLength]
  exact Nat.le_trans (historySpace d.l).1 (capacityLimit d)

theorem noTimes (d : Data p) (hi : i ≤ d.a.history.entries.length) :
    BitVec.ofNat 64 (d.key.g.times.length-i) = 0 ↔ i = d.a.history.entries.length := by
  have h := timeBound d
  rw [timeLength] at h ⊢
  rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change _ = 0 ↔ _
  omega

theorem timeNext (d : Data p) (hi : i < d.a.history.entries.length) :
    BitVec.ofNat 64 (d.key.g.times.length-i) - 1 =
      BitVec.ofNat 64 (d.key.g.times.length-(i+1)) := by
  rw [timeLength,show d.a.history.entries.length-i = d.a.history.entries.length-(i+1)+1 by omega,
    BitVec.ofNat_add]
  bv_omega

theorem ptrNext (b : Address) (old i : Nat) :
    Offset b (old + 24*i) + 24 = Offset b (old + 24*(i+1)) := by
  simp only [Offset,Nat.mul_add,Nat.mul_one,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem timeSpan (d : Data p) (hi : i < d.a.history.entries.length) :
    Span d (d.key.g.old + 24*i + 8) 8 := by
  have sz := d.valid.size
  have := (oldBounds d.l).1
  have := (historySpace d.l).1
  have := oldAligned d.l.resources
  change Span d (payload d.a.historyBlock + 24*i + 8) 8
  exact ⟨by omega,by omega⟩

attribute [local irreducible] readLE

theorem timeTest (d : Data p) (hi : i < d.a.history.entries.length) (small : t < 2^64) :
    (BitVec.ofNat 64 t).toNat ≤ (word d.a.readByte (d.key.g.old + 24*i + 8)).toNat ↔
    t ≤ d.a.history.entries[i].time := by
  have eq : readLE d.a.readByte (d.key.g.old + 24*i + 8) 8 = d.a.history.entries[i].time := by
    change (entryAt d.a.readByte (payload d.a.historyBlock + 24*i)).time = _
    rw [d.l.entries i hi]
  rw [wordNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  rw [eq]

theorem timeStop (d : Data p) (hit : cutoff d.a.ring = some t) (sk : (geometry d.l).skipped = i) :
    BitVec.ofNat 64 (d.key.g.times.length-i) = BitVec.ofNat 64 d.key.g.count ∧
    Offset d.b.state (d.key.g.old + 24*i) = Offset d.b.state d.key.g.source := by
  have eq : cutoff d.key.g.ring = some t := hit
  have skip : d.key.g.skipped = i := sk
  simp [Geometry.count,Geometry.source,eq,skip]

end Quic.HistoryReserve.Registered
