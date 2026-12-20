import Proofs.QuicStreamOutHeadLoss

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved subvalid)
open Quic.StreamRead (address)

set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {q : State}
    {i n : Nat} {value : Address}

def moveHead (q : State) (n : Nat) : State :=
  let r := q.losses.slot 0
  {q with losses := ⟨q.losses.count,fun i => if i = 0 then {r with first := r.first+n}
    else q.losses.slot i⟩}

def deleteHead (q : State) : State :=
  {q with losses := ⟨q.losses.count-1,fun i =>
    if i+1 < q.losses.count then q.losses.slot (i+1) else q.losses.slot i⟩}

def nextLoss (q : State) (n : Nat) : State :=
  if n < (lossJob q).count then moveHead q n else deleteHead (moveHead q n)

theorem nextLoss_eq (q : State) (n : Nat) :
    nextLoss q n = {q with losses := q.losses.advance n} := by
  simp only [nextLoss,lossJob,Losses.advance]
  split <;> split <;> first | rfl | omega

theorem Geometry.lossPosition (g : Geometry p b) (hi : i < 4) :
    (rangeAt b i).toNat = b.stream.toNat+(136+16*i) ∧
    (rangeAt b i+8).toNat = b.stream.toNat+(136+16*i+8) := by
  rw [rangeEnd]
  exact ⟨g.streamWordNat (i := 136+16*i) (by omega),g.streamWordNat (i := 136+16*i+8) (by omega)⟩

theorem Geometry.lossBase (g : Geometry p b) :
    (b.stream+128).toNat = b.stream.toNat+128 :=
  g.streamWordNat (i := 128) (by decide)

theorem Geometry.firstPosition (g : Geometry p b) :
    (b.stream+136).toNat = b.stream.toNat+136 :=
  g.streamWordNat (i := 136) (by decide)

theorem headWrite (p : Profile) (b : Buffers) : writes p b (b.stream+136) 8 :=
  .inl ⟨⟨b.stream+136,64⟩,by simp [Buffers.changed],includes (by decide : 8 ≤ 64)⟩

theorem DataView.move (h : DataView p b orig m q) (g : Geometry p b)
    (val : value.toNat = (q.losses.slot 0).first+n) :
    DataView p b orig (Quic.StreamFree.Registered.written m (b.stream+136) value) (moveHead q n) := by
  have pos : (b.stream+48).toNat = b.stream.toNat+48 := g.streamWordNat (i := 48) (by decide)
  have sent : (b.stream+104).toNat = b.stream.toNat+104 := g.streamWordNat (i := 104) (by decide)
  have := g.chargeBelow
  have := g.firstPosition
  refine h.update g ?_ ((wordPreserved _ _ _ _ (.inr (by omega))).trans h.flags)
    ((congrArg BitVec.toNat (wordPreserved _ _ _ _ (.inr (by omega)))).trans h.sent)
    ((congrArg BitVec.toNat (wordPreserved _ _ _ _ (.inr (by omega)))).trans h.charged) ?_
  · intro x clean
    apply if_neg
    intro hit
    apply clean ⟨b.stream+136,64⟩ (by simp [Buffers.changed])
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 8 ≤ 64) _)⟩
  constructor
  · rw [wordPreserved _ _ _ _ (.inr (by rw [g.lossBase];omega))]
    exact h.losses.count
  · intro j hj
    by_cases zero : j = 0
    · subst j
      change (wordAt _ (b.stream+136)).toNat = (q.losses.slot 0).first+n
      rw [wordWritten];exact val
    have := (g.lossPosition hj).1
    rw [wordPreserved _ _ _ _ (.inl (by omega))]
    simpa only [if_neg zero] using h.losses.first j hj
  · intro j hj
    have := (g.lossPosition hj).2
    rw [wordPreserved _ _ _ _ (.inl (by omega)),h.losses.stop j hj]
    by_cases zero : j = 0
    · subst j;rfl
    · simp only [if_neg zero]

theorem moveBound (valid : ValidLoss b q) (pending : q.losses.count ≠ 0)
    (fit : n ≤ (lossJob q).count) : (q.losses.slot 0).first+n < 2^64 := by
  obtain ⟨_,_⟩ := valid.head pending
  have small : b.q.sent.toNat < 2^64 := b.q.sent.toBitVec.isLt
  simp only [lossJob] at fit
  omega

theorem moveShort (q : State) (n : Nat) :
    (q.losses.slot 0).first+n < (q.losses.slot 0).stop ↔ n < (lossJob q).count := by
  simp only [lossJob]
  omega

end Quic.StreamOut.Registered
