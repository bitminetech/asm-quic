import Proofs.QuicCvPutPlan

namespace Quic.CvPut
open Quic.Baseline
open Quic.Put24.Contract (Profile)

variable {p : Profile} {k : Public} {n : Nat}

theorem Geometry.noOverlap (g : Geometry p n k) (ok : requiredSize ≤ k.capacity)
    {r : Region} (mem : r ∈ readLoans p n k) {i j : Nat} (hi : i < 154) (hj : j < r.size) :
    atOffset k.output i ≠ atOffset r.base j := by
  have bound : i < (outputRegion k).size := Nat.lt_of_lt_of_le hi (onSuccess g ok)
  intro eq
  exact g.separate r mem _ (inside_offset g.validOutput bound) (eq.symm ▸ inside_offset (g.validReads _ mem) hj)

theorem Geometry.away (g : Geometry p n k) {i : Nat} (hi : i < n) :
    atOffset k.entry i ≠ k.resume := by
  intro eq
  exact g.resume (eq ▸ inside_offset (g.validReads (codeRegion n k) (by simp [readLoans])) hi)

def part (k : Public) (s : Address → Byte) (i : Nat) := header k.server ++ snapshot s k.hash i

theorem partSize (k : Public) (s : Address → Byte) (i : Nat) :
    (part k s i).length = 114+i := by
  rw [part,List.length_append,header_length,snapshot_length]

theorem extendPart {s t u : Address → Byte} (g : Geometry p n k) (ok : requiredSize ≤ k.capacity)
    (i : Nat) (hi : i < 32) (prefixBytes : Writes (atOffset k.output 8) (part k s i) s t)
    (store : Writes (atOffset k.output (122+i)) [UInt8.ofBitVec (t (atOffset k.hash i))] t u) :
    Writes (atOffset k.output 8) (part k s (i+1)) s u := by
  have read : t (atOffset k.hash i) = s (atOffset k.hash i) := by
    apply prefixBytes.2
    intro j hj
    rw [partSize] at hj
    rw [offset_add]
    exact Ne.symm (g.noOverlap ok (r := hashRegion k) (by simp [readLoans]) (by omega) hi)
  rw [read] at store
  have cat := prefixBytes.cat store (by rw [partSize,offset_add]; congr 1; omega)
    (by rw [partSize,List.length_singleton]; omega)
  rw [part, snapshot_split,← List.append_assoc]
  rw [show snapshot s (atOffset k.hash i) 1 = [UInt8.ofBitVec (s (atOffset k.hash i))] from by
    simp [snapshot,List.range_succ,atOffset]]
  exact cat

theorem Writes.stable {s t : Address → Byte} (g : Geometry p n k) (ok : requiredSize ≤ k.capacity)
    (w : Writes (atOffset k.output 8) (contentBytes k s) s t)
    {r : Region} (mem : r ∈ readLoans p n k) {i : Nat} (hi : i < r.size) :
    t (atOffset r.base i) = s (atOffset r.base i) := by
  apply w.2
  intro j hj
  rw [content_size] at hj
  rw [offset_add]
  exact Ne.symm (g.noOverlap ok mem (by omega) hi)

end Quic.CvPut
