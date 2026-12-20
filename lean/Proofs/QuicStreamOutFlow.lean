import Proofs.QuicStreamOutLiveWords

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {q : State} {word : Word}
    {x y : Address} {i j : Nat}

def freshJob (b : Buffers) (q : State) : Transfer :=
  ⟨q.sent,allowance b.q q,wantFin b.q q⟩

def streamRoom (b : Buffers) (q : State) :=
  min (b.q.queue.written - q.sent) (b.q.txMax - q.sent)

theorem initialCredit (g : Geometry p b) (prior : Prior b.q q) :
    q.sent ≤ b.q.queue.written ∧ b.q.queue.written < 2^64 :=
  ⟨prior.stream ▸ g.sent, Nat.lt_trans g.offset (by decide)⟩

theorem creditBound (g : Geometry p b) (s : State) :
    allowance b.q s < 2^64 := by
  have := g.offset
  unfold allowance
  omega

theorem wordBound (h : x.toNat = i) : i < 2^64 := h ▸ x.isLt

theorem wordNat (h : i < 2^64) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem wordSub (hx : x.toNat = i) (hy : y.toNat = j) (le : j ≤ i) :
    (x-y).toNat = i-j := by
  have := wordBound hx
  rw [BitVec.toNat_sub,hx,hy,show 2^64 - j + i = (i-j)+2^64 by omega]
  simp [Nat.mod_eq_of_lt (show i-j < 2^64 by omega)]

theorem wordAdd (hx : x.toNat = i) (hy : y.toNat = j) (fit : i+j < 2^64) :
    (x+y).toNat = i+j := by
  rw [BitVec.toNat_add,hx,hy,Nat.mod_eq_of_lt fit]

theorem wordClamp (hx : x.toNat = i) (hy : y.toNat = j) :
    (if x.toNat < y.toNat then (0 : Address) else x-y).toNat = i-j := by
  split
  · next lt => simp [Nat.sub_eq_zero_of_le (show i ≤ j by omega)]
  · next le => exact wordSub hx hy (by omega)

theorem wordMin (hx : x.toNat = i) (hy : y.toNat = j) :
    (if x.toNat ≤ y.toNat then x else y).toNat = min i j := by
  split <;> omega

theorem creditEnd (g : Geometry p b) (prior : Prior b.q q)
    (start : x.toNat = q.sent) (allow : y.toNat = allowance b.q q) :
    (x+y).toNat = q.sent + allowance b.q q := by
  apply wordAdd start allow
  obtain ⟨_,_⟩ := initialCredit g prior
  unfold allowance
  omega

theorem creditStream (g : Geometry p b) (prior : Prior b.q q)
    (fit : i ≤ allowance b.q q) : q.sent+i < 2^64 := by
  obtain ⟨_,_⟩ := initialCredit g prior
  unfold allowance at fit
  omega

theorem LiveWords.creditConnection (live : LiveWords b q word)
    (fit : i ≤ allowance b.q q) : q.connSent+i < 2^64 := by
  have := wordBound live.limit
  have := wordBound live.charged
  unfold allowance at fit
  omega

theorem Geometry.connAligned (g : Geometry p b) (fit : i+8 ≤ 2240) (mod : i%8 = 0) :
    (b.connection+BitVec.ofNat 64 i).toNat % 8 = 0 := by
  have aligned := g.aligned b.arena (by simp)
  have loc : (b.connection+BitVec.ofNat 64 i).toNat = b.connection.toNat+i :=
    Quic.HeapAlloc.Registered.offset_nat (Quic.StreamFree.Registered.subvalid g.state g.connRange)
      fit (by decide)
  rw [loc,g.connection_nat]
  have := g.connAlign
  omega

end Quic.StreamOut.Registered
