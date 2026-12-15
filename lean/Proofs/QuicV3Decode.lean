import Expected.QuicV3Images
import Reference.QuicV3
import Proofs.QuicV2Decode

namespace Quic.V3
open Quic.Vget (Word relativeAddress wireBytes tagWidth accumulator width_bounds)
set_option maxHeartbeats 1000000

theorem incoming (p : Quic.Put24.Contract.Profile) : Linked.bound p = true := by
  cases p <;> decide +kernel

abbrev Bytes := Word → BitVec 8

def slice (f : Bytes) (base : Word) (i stop : Nat) :=
  wireBytes (BitVec.ofNat 64 (stop-i)) f (relativeAddress base i)

def span (f : Bytes) (base : Word) (i : Nat) := tagWidth (f (relativeAddress base i))

def value (f : Bytes) (base : Word) (i : Nat) :=
  accumulator f (relativeAddress base i) (span f base i - 1)

theorem size (f : Bytes) (base : Word) (i : Nat) :
    1 ≤ span f base i ∧ span f base i ≤ 8 := width_bounds _

theorem tail (f : Bytes) (base : Word) (i stop n : Nat) (cap : stop < 2^64)
    (fits : i+n ≤ stop) :
    (slice f base i stop).drop n = slice f base (i+n) stop := by
  have a : stop-i < 2^64 := by omega
  have b : stop-(i+n) < 2^64 := by omega
  apply List.ext_getElem
  · simp only [slice,wireBytes,List.length_drop,List.length_map,List.length_range,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]
    omega
  · intro k hk hk'
    simp only [slice,wireBytes,List.getElem_drop,List.getElem_map,List.getElem_range,
      relativeAddress,BitVec.add_assoc,← BitVec.ofNat_add,Nat.add_assoc]

theorem step (f : Bytes) (base : Word) (i stop : Nat) (cap : stop < 2^64)
    (fits : i + span f base i ≤ stop) :
    ∃ v, Vget.reference (slice f base i stop) =
      .ok (span f base i,v,slice f base (i+span f base i) stop) ∧
      BitVec.ofNat 64 v = value f base i := by
  let n := BitVec.ofNat 64 (stop-i)
  let a := relativeAddress base i
  have z : n.toNat = stop-i := Nat.mod_eq_of_lt (by omega)
  have pos := (size f base i).1
  have nz : n ≠ 0#64 := by intro eq;rw [eq] at z;simp at z;omega
  have w : Vget.width n f a = span f base i := by simp [Vget.width,nz,span,tagWidth,a]
  obtain ⟨v,ok⟩ := V2.Decode.success (n := n) (a := a) (f := f) ⟨nz,by rw [w];omega⟩
  have h := Vget.decode_nonempty n f a nz
  rw [ok] at h
  rw [w] at ok h
  refine ⟨v,?_,h.2.2.1⟩
  rw [← tail f base i stop _ cap fits]
  exact ok

theorem short (f : Bytes) (base : Word) (i stop : Nat) (cap : stop < 2^64)
    (bad : stop < i + span f base i) :
    Vget.reference (slice f base i stop) = .error 2 := by
  apply V2.Decode.failure
  rintro ⟨nz,le⟩
  have eq : (BitVec.ofNat 64 (stop-i)).toNat = stop-i := Nat.mod_eq_of_lt (by omega)
  have w : Vget.width (BitVec.ofNat 64 (stop-i)) f (relativeAddress base i) =
      span f base i := by simp [Vget.width,nz,span,tagWidth]
  rw [w,eq] at le
  have pos := (size f base i).1
  omega

theorem read_one (f : Bytes) (base : Word) (k i stop : Nat) (cap : stop < 2^64)
    (fits : i + span f base i ≤ stop) :
    read (k+1) i (slice f base i stop) =
      (read k (i+span f base i) (slice f base (i+span f base i) stop)).map
        (fun (vs,next) => (value f base i :: vs,next)) := by
  obtain ⟨v,h,e⟩ := step f base i stop cap fits
  rw [read,h,← e]
  simp only [bind,Except.bind]
  cases read k (i+span f base i) (slice f base (i+span f base i) stop) <;> rfl

theorem read_short (f : Bytes) (base : Word) (k i stop : Nat) (cap : stop < 2^64)
    (bad : stop < i + span f base i) :
    read (k+1) i (slice f base i stop) = .error 2 := by
  rw [read,short f base i stop cap bad]
  rfl

end Quic.V3
