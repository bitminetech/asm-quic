import Proofs.QuicFrameAckWork
import Proofs.QuicOnAckRanges

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)

def rowOffset (i : Nat) := 128 + 16*i

/-- The head of the parser accumulator is the last pair written. -/
def rows : List Range → Slots
  | [] => []
  | r::rs => (rowOffset rs.length+8,BitVec.ofNat 64 r.largest) ::
    (rowOffset rs.length,BitVec.ofNat 64 r.smallest) :: rows rs

variable {p : Profile} {b : Buffers} {m t u : Bytes} {xs ys : Slots}
    {rs : List Range} {i : Nat} {r : Range}

theorem rowBound (h : i ∈ (rows rs).map Prod.fst) : i+8 ≤ rowOffset rs.length := by
  induction rs with
  | nil => simp [rows] at h
  | cons r rs ih =>
    simp only [rows,List.map_cons,List.mem_cons] at h
    simp only [List.length_cons,rowOffset] at *
    rcases h with h|h|h
    · omega
    · omega
    · have := ih h; omega

theorem rowFit (room : i < Expected.capacity) : rowOffset i + 16 ≤ 12336 := by
  change i < 763 at room
  unfold rowOffset
  omega

theorem rowAddress (b : Buffers) (i : Nat) :
    b.work + 128 + BitVec.ofNat 64 (16*i) = workAt b (rowOffset i) := by
  rw [workAt,rowOffset,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem nextWord (b : Buffers) (i : Nat) :
    workAt b i + 8 = workAt b (i+8) := by
  rw [workAt,workAt,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem Working.appendRange (h : Working p b m t xs (rows rs ++ ys)) (g : Geometry p b)
    (room : rs.length < Expected.capacity)
    (temps : ∀ j ∈ ys.map Prod.fst, j+8 ≤ 128)
    (store : u = written (written t (workAt b (rowOffset rs.length))
      (BitVec.ofNat 64 r.smallest)) (workAt b (rowOffset rs.length)+8)
      (BitVec.ofNat 64 r.largest)) :
    Working p b m u xs (rows (r::rs) ++ ys) := by
  have fit := rowFit room
  have sep : ∀ j ∈ (rows rs ++ ys).map Prod.fst, j+8 ≤ rowOffset rs.length := by
    intro j hj
    rw [List.map_append,List.mem_append] at hj
    rcases hj with h|h
    · exact rowBound h
    · have := temps j h; unfold rowOffset; omega
  have low := h.workWrite g (i := rowOffset rs.length) (w := BitVec.ofNat 64 r.smallest)
    (by omega) (fun j hj => .inr (sep j hj)) rfl
  rw [nextWord] at store
  refine low.workWrite g (i := rowOffset rs.length+8) (by omega) ?_ store
  intro j hj
  rw [List.map_cons,List.mem_cons] at hj
  rcases hj with rfl|hj
  · exact .inr (Nat.le_refl _)
  · have := sep j hj; omega

open OnAck.Registered (Ranges PairData)

theorem published {a : OnAck.Registered.Buffers} {q : OnAck.Registered.Request}
    (addr : a.ranges = b.work + 128) (extent : a.rangeExtent = 12208)
    {nextPN : Nat} (valid : ∀ r ∈ rs, ValidRange nextPN r)
    (h : Words b.workspace m (rows rs ++ ys)) {tail : List OnAck.Range}
    (after : Ranges a q m rs.length tail) :
    Ranges a q m 0 (rs.reverse.map Range.receipt ++ tail) := by
  induction rs generalizing tail with
  | nil => simpa using after
  | cons r rs ih =>
    have hi := h.value (rowOffset rs.length+8) (BitVec.ofNat 64 r.largest) List.mem_cons_self
    have lo := h.value (rowOffset rs.length) (BitVec.ofNat 64 r.smallest)
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have bound := h.bounds (rowOffset rs.length+8) (BitVec.ofNat 64 r.largest) List.mem_cons_self
    change rowOffset rs.length + 8 + 8 ≤ 12336 at bound
    have v := valid r List.mem_cons_self
    unfold ValidRange at v
    have row : PairData a m rs.length r.receipt := by
      refine ⟨by rw [extent]; unfold rowOffset at bound; omega,?_,?_⟩
      · rw [OnAck.Registered.pair,addr,rowAddress]
        change (wordAt m (b.workspace.base + BitVec.ofNat 64 (rowOffset rs.length))).toNat =
          r.smallest
        rw [lo,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      · rw [OnAck.Registered.pair,addr,rowAddress,nextWord]
        change (wordAt m (b.workspace.base + BitVec.ofNat 64 (rowOffset rs.length+8))).toNat =
          r.largest
        rw [hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have old : Words b.workspace m (rows rs ++ ys) :=
      ⟨fun _ _ he => h.bounds _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)),
       fun _ _ he => h.value _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))⟩
    rw [List.reverse_cons,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    exact ih (fun t ht => valid t (List.mem_cons_of_mem _ ht)) old (.cons row after)

end Quic.FrameAck.Registered
