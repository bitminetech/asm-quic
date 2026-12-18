import Expected.QuicSegmentAddInput

namespace Quic.SegmentAdd
open Quic.HeapAlloc (Bytes)

variable {m : Bytes} {lower node pos stop link i : Nat} {rest : List Nat}

theorem covered_cons : Covered m (node :: rest) i ↔
    (left m node ≤ i ∧ i < right m node) ∨ Covered m rest i := by
  simp [Covered]

theorem missing_cons (g : Gap) (gs : List Gap) :
    Missing (g :: gs) i ↔ (g.start ≤ i ∧ i < g.stop) ∨ Missing gs i := by
  simp [Missing]

theorem Ordered.start_le (sorted : Ordered m lower rest) (hit : Covered m rest i) : lower ≤ i := by
  induction rest generalizing lower with
  | nil => simp [Covered] at hit
  | cons n ns ih =>
    rw [covered_cons] at hit
    rw [Ordered] at sorted
    rcases hit with first | later
    · omega
    · have := ih sorted.2.2.2 later
      omega

/-- Gap generation is precisely interval subtraction, including when a
received span starts or ends in the interior of an existing record. -/
theorem missing_iff (sorted : Ordered m lower rest) :
    Missing (gaps m stop rest link pos) i ↔ pos ≤ i ∧ i < stop ∧ ¬ Covered m rest i := by
  induction rest generalizing lower link pos with
  | nil =>
    rw [gaps]
    split <;> simp [Covered,Missing] <;> omega
  | cons n ns ih =>
    rw [Ordered] at sorted
    have ordered := sorted.2.2.2
    have prior : Covered m ns i → right m n ≤ i := ordered.start_le
    have next := ih (link := n) (pos := max pos (right m n)) ordered
    rw [covered_cons,gaps]
    split
    · dsimp only
      split
      · rw [missing_cons,next]
        dsimp only
        by_cases hit : Covered m ns i
        · have later := prior hit
          simp [hit];omega
        · simp [hit];omega
      · rw [next];by_cases hit : Covered m ns i <;> simp [hit] <;> omega
    · simp [Missing];omega

theorem gaps_done (m : Bytes) (rest : List Nat) (link : Nat) (done : stop ≤ pos) :
    gaps m stop rest link pos = [] := by
  cases rest <;> simp [gaps,Nat.not_lt.mpr done]

theorem gaps_order (sorted : Ordered m lower rest) :
    (gaps m stop rest link pos).length ≤ rest.length + 1 ∧
    ∀ g ∈ gaps m stop rest link pos, pos ≤ g.start ∧ g.start < g.stop ∧ g.stop ≤ stop := by
  induction rest generalizing lower link pos with
  | nil =>
    rw [gaps];split <;> simp_all
  | cons n ns ih =>
    rw [Ordered] at sorted
    obtain ⟨bound,within⟩ := ih (link := n) (pos := max pos (right m n)) sorted.2.2.2
    rw [gaps]
    split
    · dsimp only
      have later : ∀ g ∈ gaps m stop ns n (max pos (right m n)),
          pos ≤ g.start ∧ g.start < g.stop ∧ g.stop ≤ stop := by
        intro g mem
        have := within g mem
        omega
      split
      · simp only [List.length_cons,List.forall_mem_cons]
        exact ⟨by omega,⟨by omega,by omega,by omega⟩,later⟩
      · exact ⟨by simp only [List.length_cons];omega,later⟩
    · simp

end Quic.SegmentAdd
