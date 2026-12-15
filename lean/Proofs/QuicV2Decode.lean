import Proofs.QuicV2Reference
import Proofs.QuicVgetReference

namespace Quic.V2.Decode
open Quic.Vget

abbrev Bytes := Word → BitVec 8

theorem bytes_eq {n m a b : Word} {f g : Bytes} (same : n = m)
    (cells : ∀ i < n.toNat, f (relativeAddress a i) = g (relativeAddress b i)) :
    wireBytes n f a = wireBytes m g b := by
  subst m
  exact List.map_congr_left fun i h => congrArg UInt8.ofBitVec (cells i (List.mem_range.mp h))

theorem staged_bytes {n m a b : Word} {f g : Bytes} {k : Nat}
    (size : m.toNat = min 8 (n.toNat - k))
    (copied : ∀ i < m.toNat, g (relativeAddress b i) = f (relativeAddress a (k+i))) :
    wireBytes m g b = ((wireBytes n f a).drop k).take 8 := by
  apply List.ext_getElem
  · simp [wireBytes,size]
  · intro i hi hj
    have h : i < m.toNat := by simpa [wireBytes] using hi
    simp only [wireBytes,List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_range,
      copied i h]

theorem same_width {n a b : Word} {f g : Bytes} (h : wireBytes n f a = wireBytes n g b) :
    width n f a = width n g b := by
  by_cases hn : n = 0#64
  · simp [width,hn]
  have pos : 0 < n.toNat := Nat.pos_of_ne_zero fun e => hn (BitVec.eq_of_toNat_eq e)
  have take := congrArg (fun xs : List UInt8 => xs[0]?) h
  have eq : f a = g b := by
    simp [wireBytes,List.getElem?_eq_getElem,relativeAddress,pos] at take
    exact take
  simp [width,eq]

def Fits (n : Word) (k : Nat) := n ≠ 0#64 ∧ k ≤ n.toNat

theorem success {n a : Word} {f : Bytes} (h : Fits n (width n f a)) :
    ∃ v, Vget.reference (wireBytes n f a) =
      .ok (width n f a,v,(wireBytes n f a).drop (width n f a)) := by
  obtain ⟨ne,le⟩ := h
  have d := decode_nonempty n f a ne
  have eq : width n f a = tagWidth (f a) := by simp [width,ne,tagWidth]
  rw [eq] at le ⊢
  cases e : Vget.reference (wireBytes n f a) with
  | error code =>
    rw [e] at d
    exact (Nat.not_lt.mpr le d.2).elim
  | ok p =>
    obtain ⟨w,v,rest⟩ := p
    rw [e] at d
    exact ⟨v,by rw [d.2.2.2,d.1]⟩

theorem failure {n a : Word} {f : Bytes} (h : ¬ Fits n (width n f a)) :
    Vget.reference (wireBytes n f a) = .error 2 := by
  by_cases ne : n = 0#64
  · subst n; rfl
  have d := decode_nonempty n f a ne
  cases e : Vget.reference (wireBytes n f a) with
  | error code =>
    rw [e] at d
    rw [d.1]
  | ok p =>
    obtain ⟨w,v,rest⟩ := p
    rw [e] at d
    exact (h ⟨ne,by simpa [width,ne,tagWidth] using d.2.1⟩).elim

theorem failed_first {bytes : List UInt8} (bad : Vget.reference bytes = .error 2) :
    result bytes = .error 2 := by
  rw [← staged_eq_reference]
  simp [staged,bad,bind,Except.bind]

theorem failed_second {bytes : List UInt8} {k v : Nat}
    (good : Vget.reference bytes = .ok (k,v,bytes.drop k))
    (bad : Vget.reference ((bytes.drop k).take 8) = .error 2) :
    result bytes = .error 2 := by
  rw [← staged_eq_reference]
  simp [staged,good,bad,bind,Except.bind]

theorem pair {bytes : List UInt8} {k v w u : Nat} {rest}
    (good : Vget.reference bytes = .ok (k,v,bytes.drop k))
    (next : Vget.reference ((bytes.drop k).take 8) = .ok (w,u,rest)) :
    result bytes = .ok (k+w,v,u) := by
  rw [← staged_eq_reference]
  simp [staged,good,next,bind,Except.bind,pure,Except.pure]

end Quic.V2.Decode
