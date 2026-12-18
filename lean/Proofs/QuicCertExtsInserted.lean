import Proofs.QuicCertExtsDirectory

namespace Quic.CertExts.Registered
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.Put24.Contract (Profile)
open Quic.StreamDropRx (readLE_agree read_write_eq)
open Quic.Baseline

variable {p : Profile} {b : Buffers} {m orig q : Bytes} {d : Target} {xs : Key}
    {seen : List Key} {rows : Directory}

def addRow (p : Profile) (b : Buffers) (m : Bytes) (d : Target) : Bytes :=
  let i := rowAddr p b d.count
  (Write.mk (i+2) 2 d.width).apply ((Write.mk i 2 d.pos).apply m)

structure Inserted (p : Profile) (b : Buffers) (m q : Bytes) (d : Target) : Prop where
  area : ChangedWithin (rowAddr p b d.count) (rowAddr p b d.count+4) m q
  offset : readLE q (rowAddr p b d.count) 2 = d.pos
  len : readLE q (rowAddr p b d.count+2) 2 = d.width

theorem putRow (p : Profile) (b : Buffers) (m : Bytes)
    (first : d.pos < 2056) (len : d.width ≤ 2048) :
    Inserted p b m (addRow p b m d) d := by
  let i := rowAddr p b d.count
  let m1 := (Write.mk i 2 d.pos).apply m
  have lo : readLE m1 i 2 = d.pos := by
    have eq := read_write_eq m ⟨i,2,d.pos⟩
    exact eq.trans (Nat.mod_eq_of_lt (by change d.pos < 65536;omega))
  have hi : readLE (addRow p b m d) (i+2) 2 = d.width := by
    have eq := read_write_eq m1 ⟨i+2,2,d.width⟩
    exact eq.trans (Nat.mod_eq_of_lt (by change d.width < 65536;omega))
  refine ⟨?_,?_,hi⟩
  · exact ChangedWithin.chain (ChangedWithin.store (atByte := i) (width := 2)
      m d.pos (Nat.le_refl _) (by unfold i;omega)) (ChangedWithin.store m1 d.width (by omega) (by omega))
  · refine Eq.trans (readLE_agree ?_) lo
    intro k hk
    change (Write.mk (i+2) 2 d.width).apply m1 (i+k) = _
    unfold Write.apply
    dsimp only
    rw [if_neg (by omega)]

theorem Inserted.localChange (h : Inserted p b m q d) (cap : d.count < 292) :
    LocalChange p b m q := by
  intro i diff
  have insideRow := h.area i diff
  unfold rowAddr at insideRow
  unfold workStart;omega

theorem Inserted.acc (h : Inserted p b m q d) (g : Geometry p b) {r : Result}
    (v : Accumulator p b m r) : Accumulator p b q r := by
  apply v.above (n := rowAddr p b d.count+4) g
  intro i diff
  have := h.area i diff
  unfold rowAddr at *;omega

theorem Inserted.unchanged (h : Inserted p b m q d) {i : Nat} (lt : i < rowAddr p b d.count) :
    m i = q i := by
  exact Classical.byContradiction (fun ne => Nat.not_le_of_gt lt (h.area i (Ne.symm ne)).1)

theorem Inserted.locations (h : Inserted p b m q d) (len : rows.length = d.count)
    (v : Locations p b m rows) (xs : Key) : Locations p b q (rows ++ [(d.pos,xs)]) := by
  have old : Locations p b q rows := v.preserve (fun _ _ lt => h.unchanged (by rwa [len] at lt))
  apply old.add
  rw [len];exact h.offset

theorem Inserted.table (h : Inserted p b m q d) (len : seen.length = d.count)
    (v : Table p b orig m seen)
    (w : Window b orig d.pos ⟨xs.toArray⟩) (first : d.pos < 2056)
    (size : xs.length = d.width) (lo : 0 < d.width) (hi : d.width ≤ 2048) :
    Table p b orig q (seen ++ [xs]) := by
  have old : Table p b orig q seen := v.preserve (fun _ _ lt => h.unchanged (by rw [len] at lt;exact lt))
  intro i lt
  by_cases mem : i < seen.length
  · rw [List.getElem_append_left mem];exact old i mem
  · simp only [List.length_append,List.length_singleton] at lt
    have e : i = seen.length := by omega
    subst i
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self,List.getElem_cons_zero,len]
    exact ⟨by omega,by omega,d.pos,first,w,h.offset,h.len.trans size.symm⟩

end Quic.CertExts.Registered
