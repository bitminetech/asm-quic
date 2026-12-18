import Proofs.QuicCertExtsRows

namespace Quic.CertExts.Registered

open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.StreamDropRx (readLE_agree)

/-- The log uses the offset chosen when each earlier key was parsed.
    Equal substrings can occur at different offsets within the certificate. -/
abbrev Directory := List (Nat × Key)

def rowAddr (p : Profile) (b : Buffers) (j : Nat) := (b.stage p).toNat + 96 + 4*j

def Locations (p : Profile) (b : Buffers) (m : Bytes) (rows : Directory) :=
  ∀ i (h : i < rows.length), readLE m (rowAddr p b i) 2 = rows[i].1

variable {p : Profile} {b : Buffers} {m orig q : Bytes} {rows : Directory} {j : Nat}

theorem Locations.empty : Locations p b m [] := fun _ h => by contradiction

theorem Locations.preserve (h : Locations p b m rows)
    (same : ∀ i, rowAddr p b 0 ≤ i → i < rowAddr p b rows.length → m i = q i) :
    Locations p b q rows := by
  intro i hi
  refine Eq.trans (readLE_agree ?_) (h i hi)
  intro k hk
  exact (same _ (by unfold rowAddr;omega) (by unfold rowAddr;omega)).symm

theorem Locations.work (h : Locations p b m rows) (w : Work p b m q) :
    Locations p b q rows := by
  apply h.preserve
  intro i lo _
  apply Classical.byContradiction
  intro ne
  have := w _ (Ne.symm ne)
  unfold rowAddr at lo;omega

theorem Locations.add (h : Locations p b m rows) {entry : Nat × Key}
    (v : readLE m (rowAddr p b rows.length) 2 = entry.1) : Locations p b m (rows ++ [entry]) := by
  intro i hi
  by_cases lt : i < rows.length
  · rw [List.getElem_append_left lt]; exact h i lt
  · simp only [List.length_append,List.length_singleton] at hi
    have eq : i = rows.length := by omega
    subst i
    simpa using v

structure Recorded (p : Profile) (b : Buffers) (orig m : Bytes) (j off : Nat) (xs : Key) : Prop where
  pos : 0 < xs.length
  bound : xs.length ≤ 2048
  series : Series b orig off xs
  first : readLE m (rowAddr p b j) 2 = off
  size : readLE m (rowAddr p b j + 2) 2 = xs.length

def RecordedRows (p : Profile) (b : Buffers) (orig m : Bytes) (j : Nat) (rows : Directory) :=
  ∀ i (hi : i < rows.length), Recorded p b orig m (j+i) rows[i].1 rows[i].2

theorem Locations.recorded {seen : List Key} (h : Locations p b m rows)
    (keys : rows.map Prod.snd = seen) (tab : Table p b orig m seen) :
    RecordedRows p b orig m 0 rows := by
  subst seen
  intro i hi
  have r := tab i (by simpa)
  rw [List.getElem_map] at r
  obtain ⟨pos,limit,off,_,w,first,size⟩ := r
  have eq : off = rows[i].1 := first.symm.trans (h i hi)
  rw [eq] at w first
  rw [Nat.zero_add]
  refine ⟨pos,limit,?_,first,size⟩
  simpa using w.series

variable {off : Nat} {xs : Key}

theorem RecordedRows.head (t : RecordedRows p b orig m j ((off,xs)::rows)) :
    Recorded p b orig m j off xs := t 0 (by simp)

theorem RecordedRows.tail (t : RecordedRows p b orig m j ((off,xs)::rows)) :
    RecordedRows p b orig m (j+1) rows := by
  intro i hi
  have r := t (i+1) (by simpa)
  rw [List.getElem_cons_succ] at r
  rw [show j+1+i = j+(i+1) by omega];exact r

end Quic.CertExts.Registered
