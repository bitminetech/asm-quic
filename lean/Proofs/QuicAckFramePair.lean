import Proofs.QuicAckFrameDelay
namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset)
variable {x : Input} {i : Nat} {r : Interval} {b : Buffers} {m s : Bytes} {p : Profile}

def Found (x : Input) (i : Nat) (r : Interval) := (x.first :: x.rest)[i]? = some r

theorem Found.words (h : Found x i r) (a : Inputs b m x) (g : Geometry p b) (f : Stable p b s m) :
    Word p b s (rangeAt b i) (number r.low) ∧ Word p b s (rangeAt b i + 8) (number r.high) := by
  rw [range_high]
  exact a.rangeWords g f h

theorem Found.pair (h : Found x i r) (valid : Valid x) (g : Geometry p b) :
    reads p b (rangeAt b i) 16 := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [List.length_cons] at lt
  have := valid.count
  exact .inl (inside_offset (g.valid b.record (by simp [Buffers.regions])) (d := 80+16*i) (w := 16)
    (by change _ ≤ 496; omega) (by decide))

theorem spanNumber (ok : r.low.val ≤ r.high.val) : number r.high - number r.low = number (span r) :=
  subNat ok

theorem gapNumber {prev : Varint} (ok : r.high.val + 2 ≤ prev.val) :
    number prev - number r.high - 2 = number (gap prev r) := by
  unfold number
  rw [subNat (by omega)]
  exact subNat (k := 2) (by omega)

end Quic.AckFrame.Registered
