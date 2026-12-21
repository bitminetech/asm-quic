import Proofs.QuicFramesOutExtend
import Proofs.QuicFramesOutLengthEffect

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (submem subinside)
open Quic.StreamFrame.Registered (Placed ByteWrite)

variable {p : Profile} {b : Buffers} {q : State} {n : Nat} {m t u : Bytes}

theorem lengthReads (g : Geometry p b) :
    reads p b (scratchAt p b 8) 1 ∧ reads p b (scratchAt p b 8+1) 1 := by
  have small (d : Nat) (fit : d+1 ≤ 8) :
      reads p b (scratchAt p b 8 + BitVec.ofNat 64 d) 1 :=
    .inr (.inr (.inr (subinside (Geometry.scratchStack p b)
      (subinside (lengthOutput g) (inside_offset (lengthValid g) fit (by decide))))))
  exact ⟨by simpa using small 0 (by decide),small 1 (by decide)⟩

theorem LengthPair.transfer (pair : LengthPair p b q m) (g : Geometry p b)
    (fit : b.start + n + 2 ≤ 1184)
    (lo : ByteWrite m t (b.atByte n) (m (scratchAt p b 8).toNat))
    (hi : ByteWrite t u (b.atByte n+1) (t (scratchAt p b 8+1).toNat)) :
    Placed m u (b.atByte n) (lengthBytes b q) := by
  have away : scratchAt p b 8 + 1 ≠ b.atByte n := by
    intro eq
    have hit : (b.scratch p).Contains (scratchAt p b 8+1) :=
      submem (lengthOutput g) (offset_in (lengthValid g) (includes (Nat.le_refl 8)) (d := 1) (by decide))
    rw [eq] at hit
    exact g.wireStack _ (g.atByteHit (by omega)) (submem (Geometry.scratchStack p b) hit)
  rw [lo _,if_neg away] at hi
  rw [← pair]
  exact lo.single.append hi.single (g.atByteBound (by change _ + 2 ≤ 1184;exact fit))

end Quic.FramesOut.Registered
