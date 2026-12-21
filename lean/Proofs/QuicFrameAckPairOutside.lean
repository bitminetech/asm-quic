import Expected.QuicFrameAckPair
import Proofs.QuicFrameAckPairOutcome
namespace Quic.FrameAck.Registered.PairCall
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (submem)
open Quic.Vget (relativeAddress)

def Outside (p : Profile) (b : Buffers) (read next : Address → BitVec 8) :=
  ∀ v, ¬ (stack p b).Contains v → ¬ (output p b).Contains v → next v = read v

variable {p : Profile} {b : Buffers} {r : Region} {v : Address}

theorem miss (valid : r.Valid) (h : ¬ r.Contains v) :
    ∀ i < r.size, v ≠ relativeAddress r.base i := by
  rintro i hi rfl
  exact h (offset_in valid ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)

theorem outMiss (g : Geometry p b) (h : ¬ (output p b).Contains v) {i : Nat} (fit : i+8 ≤ 24) :
    ∀ j < 8, v ≠ arg p b 24 + BitVec.ofNat 64 i + BitVec.ofNat 64 j := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact miss (outputValid g) h _ (by change i+j < 24;omega)

theorem Outside.fixed {read next : Address → BitVec 8} (f : Outside p b read next)
    (g : Geometry p b) (v : Address) (no : ¬ Writable p b v) : next v = read v :=
  f v (fun hit => no (.inr (.inr (.inr (submem (stackHit g) hit)))))
    (fun hit => no (.inr (.inr (.inr (submem (outputHit g) hit)))))

theorem offsets (p : Profile) (b : Buffers) :
    arg p b 24 + 8 = arg p b 32 ∧ arg p b 24 + 16 = arg p b 40 := by
  simp only [arg,relativeAddress,BitVec.add_assoc]
  exact ⟨rfl,rfl⟩

end Quic.FrameAck.Registered.PairCall
