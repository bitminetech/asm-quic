import Proofs.QuicHistoryReserveDestination
import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveTime

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc
attribute [local irreducible] readLE

variable {i : Nat}

theorem slotsBound (d : Data p) : d.key.g.ring.length ≤ d.key.g.cap ∧ d.key.g.cap < 2^64 := by
  have := d.l.trailer
  have sent := d.l.admitted.2.2.2.2.2.2.1
  have heap := d.l.admitted.2.2.1
  have := d.l.admitted.1
  unfold Extent.Fits at sent heap
  exact ⟨d.l.occupied,show d.l.cap < 2^64 by omega⟩

theorem noSlots (d : Data p) (hi : i ≤ d.a.ring.length) :
    BitVec.ofNat 64 (d.key.g.ring.length-i) = 0 ↔ i = d.a.ring.length := by
  have h := Nat.lt_of_le_of_lt (slotsBound d).1 (slotsBound d).2
  change i ≤ d.key.g.ring.length at hi
  change _ ↔ i = d.key.g.ring.length
  rw [BitVec.toNat_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change _ = 0 ↔ _
  omega

theorem slotDec (d : Data p) (hi : i < d.a.ring.length) :
    BitVec.ofNat 64 (d.key.g.ring.length-i) - 1 =
      BitVec.ofNat 64 (d.key.g.ring.length-(i+1)) := by
  change i < d.key.g.ring.length at hi
  rw [show d.key.g.ring.length-i = d.key.g.ring.length-(i+1)+1 by omega,BitVec.ofNat_add]
  bv_omega

theorem ringStop (d : Data p) (hit : cutoff d.a.ring = none) :
    0 = BitVec.ofNat 64 d.key.g.count ∧
    Offset d.b.state d.key.g.old = Offset d.b.state d.key.g.source := by
  have eq : cutoff d.key.g.ring = none := hit
  simp [Geometry.count,Geometry.source,Geometry.skipped,eq]

theorem slotSpan (d : Data p) (hi : i < d.a.ring.length) : Span d (d.key.g.slot i) 128 := by
  have fit : d.key.g.slot i + 128 ≤ d.key.g.trailer := recordFits d.l hi
  have := (trailerSpan d).fit
  have al := ownedAligned d.l.resources (x := d.a.sentBlock) List.mem_cons_self
  refine ⟨by omega,?_⟩
  change (d.a.sentBlock.start+16+128*((d.l.head+i)%d.l.cap)) % 8 = 0
  omega

theorem slotWrap (d : Data p) (hi : i < d.a.ring.length) :
    Offset d.b.state (d.key.g.slot i) + 128 = Offset d.b.state d.key.g.trailer ↔
      d.key.g.slot i + 128 = d.key.g.trailer := by
  have fit : d.key.g.slot i + 128 ≤ d.key.g.trailer := recordFits d.l hi
  have := (trailerSpan d).fit
  have := d.l.admitted.1
  have := d.valid.size
  have eq := wordEq (i := d.key.g.slot i + 128) (j := d.key.g.trailer) (by omega) (by omega)
  rw [← eq,BitVec.ofNat_add]
  unfold Offset
  bv_omega

theorem slotStep (d : Data p) (hi : i < d.a.ring.length) :
    (if d.key.g.slot i + 128 = d.key.g.trailer then Offset d.b.state d.key.g.sent
      else Offset d.b.state (d.key.g.slot i) + 128) = Offset d.b.state (d.key.g.slot (i+1)) := by
  have h : d.key.g.slot (i+1) = if d.key.g.slot i + 128 = d.key.g.trailer then d.key.g.sent
      else d.key.g.slot i + 128 := recordWrap d.l hi
  rw [h];split
  · rfl
  · exact offPlus _ _ 128

theorem foundTime (d : Data p) (hi : i < d.a.ring.length) :
    word d.a.readByte (d.key.g.slot i + 8) = BitVec.ofNat 64 d.a.ring[i].time := by
  change BitVec.ofNat 64 (endpoint d.a.readByte (recordAt d.a d.l.cap d.l.head i)).time = _
  rw [d.l.slots i hi]

def bothBits (x : Address) := (x >>> (24 : Nat)) &&& 3

theorem bothBitsTest (v : Address) :
    bothBits v = 3 ↔ v.getLsbD 24 = true ∧ v.getLsbD 25 = true := by
  constructor
  · intro h
    have a := congrArg (fun x : Address => x.getLsbD 0) h
    have b := congrArg (fun x : Address => x.getLsbD 1) h
    exact ⟨by simpa [bothBits] using a, by simpa [bothBits] using b⟩
  · rintro ⟨a,b⟩
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases h : j = 0
    · subst j;simp [bothBits,a]
    by_cases h' : j = 1
    · subst j;simp [bothBits,b]
    have m : (3 : Address).getLsbD j = false := by
      change (BitVec.ofNat 64 (2^0) ||| BitVec.ofNat 64 (2^1)).getLsbD j = false
      simp only [BitVec.getLsbD_or,BitVec.getLsbD_ofNat,Nat.testBit_two_pow]
      simp [Ne.symm h,Ne.symm h']
    rw [bothBits,BitVec.getLsbD_and,m,Bool.and_false]

theorem slotTest (d : Data p) (hi : i < d.a.ring.length) :
    bothBits (word d.a.readByte (d.key.g.slot i + 16)) = 3 ↔ qualified d.a.ring[i] = true := by
  rw [bothBitsTest,← d.l.slots i hi]
  change (word d.a.readByte (recordAt d.a d.l.cap d.l.head i+16)).getLsbD 24 = true ∧
    (word d.a.readByte (recordAt d.a d.l.cap d.l.head i+16)).getLsbD 25 = true ↔ _
  unfold word
  rw [BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat]
  simp [qualified,endpoint]

end Quic.HistoryReserve.Registered
