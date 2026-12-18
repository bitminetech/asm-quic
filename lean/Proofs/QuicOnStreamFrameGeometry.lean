import Proofs.QuicOnStreamFrameRoute

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {p : Profile} {b : Buffers}

def index : Callee → Nat
  | .peer => 4
  | .segment => 1
  | .limits => 2

theorem index_valid (p : Profile) (b : Buffers) (k : Callee) : index k < (b.images p).length := by
  change index k < 10
  cases k <;> decide

def body (p : Profile) (b : Buffers) (k : Callee) : Region :=
  (b.images p)[index k]'(index_valid p b k)

theorem body_entry (p : Profile) (b : Buffers) (k : Callee) :
    (body p b k).Contains (b.child k) := by
  have base : (body p b k).base = b.child k := by cases k <;> rfl
  have pos : 0 < (body p b k).size := by
    cases k <;> cases p <;> exact Nat.succ_le_succ (Nat.zero_le _)
  unfold Region.Contains
  rw [base]
  omega

theorem Geometry.images_apart (g : Geometry p b) :
    (b.images p).Pairwise Region.Disjoint :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp g.apart).2).2).2).2

theorem Geometry.separate (g : Geometry p b) : Separate p b := by
  have apart := List.pairwise_iff_getElem.mp g.images_apart
  have before (k j : Callee) (lt : index k < index j) : b.child k ≠ b.child j := by
    have dis : (body p b k).Disjoint (body p b j) :=
      apart _ _ (index_valid p b k) (index_valid p b j) lt
    intro eq
    exact dis _ (body_entry p b k) (eq.symm ▸ body_entry p b j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k inCode
    have dis : (b.code p).Disjoint (body p b k) :=
      apart 0 _ (by exact Nat.succ_pos _) (index_valid p b k) (by cases k <;> decide)
    exact dis _ inCode (body_entry p b k)
  · intro k j eq
    have ids : index k = index j := by
      have a : ¬ index k < index j := fun h => before k j h eq
      have d : ¬ index j < index k := fun h => before j k h eq.symm
      omega
    cases k <;> cases j <;> first | rfl | exact absurd ids (by decide)
  · exact g.returns _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · intro k eq
    have mem : body p b k ∈ b.images p := List.getElem_mem (index_valid p b k)
    exact g.returns _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))) (eq ▸ body_entry p b k)

end Quic.OnStreamFrame.Registered
