import Proofs.QuicCertExtsSample

namespace Quic.CertExts.Registered
open Quic.HeapAlloc (Bytes)

variable {b : Buffers} {m : Bytes} {i : Nat} {v : UInt8} {xs : Key}

structure Series (b : Buffers) (m : Bytes) (i : Nat) (xs : Key) : Prop where
  within : Within b i xs.length
  point : ∀ j (hj : j < xs.length), Sample b m (i+j) xs[j]

theorem Window.series {x : Input} (w : Window b m i x) :
    Series b m i x.data.toList := by
  refine ⟨w.listWithin,?_⟩
  intro j hj
  rw [Array.getElem_toList]
  exact w.sample (by rwa [Array.length_toList] at hj)

theorem Series.head (s : Series b m i (v::xs)) : Sample b m i v :=
  s.point 0 (by simp)

theorem Series.tail (s : Series b m i (v::xs)) : Series b m (i+1) xs := by
  refine ⟨s.within.segment (by simp [Nat.add_comm]),?_⟩
  intro j hj
  have atNext := s.point (j+1) (by simpa)
  rw [List.getElem_cons_succ] at atNext
  rw [show i+1+j = i+(j+1) by omega];exact atNext

end Quic.CertExts.Registered
