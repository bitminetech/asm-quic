import Expected.QuicHistoryReserveContract
import Proofs.QuicHeapAllocRebuild
import Proofs.QuicHistoryReserveReference
import Proofs.QuicHistoryReserveRelease

namespace Quic.HistoryReserve.Registered
open Quic.HeapAlloc
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

variable {a : Input} {base want order : Nat}


variable {m : Bytes} {p d c n : Nat}

theorem suffix (l : Layout a) :
    a.history.entries.drop (a.history.entries.length - (retained a).length) = retained a := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ring,hist,_⟩ := l.admitted
  have eq : (match firstQualified a.ring with
    | none => []
    | some cutoff => a.history.entries.dropWhile (fun e => decide (e.time < cutoff))) =
      retained a := scans_retain_mandatory_suffix ring hist
  rw [← eq]
  split
  · simp
  · rename_i cutoff _
    generalize a.history.entries = xs
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      by_cases lt : e.time < cutoff
      · have le := congrArg List.length ih
        rw [List.length_drop] at le
        simp only [List.dropWhile_cons,decide_eq_true_eq,lt,if_true,List.length_cons]
        rw [show xs.length + 1 - (xs.dropWhile (fun e => decide (e.time < cutoff))).length =
          (xs.length - (xs.dropWhile (fun e => decide (e.time < cutoff))).length) + 1 by omega]
        exact ih
      · simp [lt]

theorem retainedEntry (l : Layout a) (i : Nat) (hi : i < (retained a).length) :
    entryAt a.readByte (keptStart a + 24*i) = (retained a)[i] := by
  let skip := a.history.entries.length - (retained a).length
  have h : i < (a.history.entries.drop skip).length := by rw [show a.history.entries.drop skip = _ from suffix l];exact hi
  have eq : (a.history.entries.drop skip)[i] = (retained a)[i] :=
    List.getElem_of_eq (suffix l) h
  rw [← eq,List.getElem_drop,← l.entries]
  unfold keptStart skip
  rw [Nat.mul_add,Nat.add_assoc]

theorem publishWords (m : Bytes) (p : Nat)
    (hd : d < 2^64) (hc : c < 2^64) (hn : n < 2^64) :
    readLE (publish m p d c n) p 8 = d ∧
    readLE (publish m p d c n) (p+8) 8 = c ∧
    readLE (publish m p d c n) (p+16) 8 = n := by
  let a₀ := Write.mk p 8 d
  let a₁ := Write.mk (p+8) 8 c
  let a₂ := Write.mk (p+16) 8 n
  change Carve.reads (a₂.apply (a₁.apply (a₀.apply m))) a₀ ∧
    Carve.reads (a₂.apply (a₁.apply (a₀.apply m))) a₁ ∧
    Carve.reads (a₂.apply (a₁.apply (a₀.apply m))) a₂
  refine ⟨?_,?_,Carve.readWritten _ _ (.inr rfl) hn⟩
  · unfold Carve.reads
    rw [Carve.readOther _ (w := a₀) (x := a₂) (.inl (by simp [a₀,a₂])),
      Carve.readOther _ (w := a₀) (x := a₁) (.inl (Nat.le_refl _))]
    exact Carve.readWritten _ _ (.inr rfl) hd
  · unfold Carve.reads
    rw [Carve.readOther _ (w := a₁) (x := a₂) (.inl (Nat.le_refl _))]
    exact Carve.readWritten _ _ (.inr rfl) hc

theorem stageRead (l : Layout a) {out : Option Extent} {i : Nat}
    (within : i + 8 ≤ 24*(retained a).length)
    (apart : payload out + 24*(retained a).length ≤ descriptor a l.cap ∨
      descriptor a l.cap + 24 ≤ payload out) :
    readLE (stage a l.cap m out c) (payload out + i) 8 =
    readLE a.readByte (keptStart a + i) 8 := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn]
  have eq : stage a l.cap m out c (payload out+i+j) =
      compact a m (payload out) (payload out+i+j) := by
    apply Classical.byContradiction
    intro ne
    have pos := publishChanges (m := compact a m (payload out))
      (whereAt := descriptor a l.cap) (dest := payload out) (cap := c)
      (n := (retained a).length) ne
    omega
  rw [eq,compact,if_pos (by omega)]
  congr 1
  omega

theorem stageEncodes (l : Layout a) {out : Option Extent}
    (hd : payload out < 2^64) (hc : c < 2^64) (hn : (retained a).length < 2^64)
    (apart : payload out + 24*(retained a).length ≤ descriptor a l.cap ∨
      descriptor a l.cap + 24 ≤ payload out) :
    Encodes (stage a l.cap m out c) (descriptor a l.cap) out ⟨c,retained a⟩ := by
  have words := publishWords (compact a m (payload out)) (descriptor a l.cap) hd hc hn
  refine ⟨words.1,words.2.1,words.2.2,?_⟩
  intro i hi
  change i < (retained a).length at hi
  refine Eq.trans ?_ (retainedEntry l i hi)
  unfold entryAt
  simp only [Nat.add_assoc]
  rw [stageRead l (by omega) apart,stageRead l (by omega) apart,stageRead l (by omega) apart]

end Quic.HistoryReserve.Registered
