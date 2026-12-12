import Expected.QuicCryptoUnackedContract

namespace Quic.CryptoUnacked

/-- The permitted minima are the send cursor and the CRYPTO offsets belonging
    to live records in the selected packet number space. -/
def Candidates (space : UInt8) (sent : UInt64) (records : List Record) (v : UInt64) : Prop :=
  v = sent ∨ ∃ record ∈ records, record.live = true ∧ record.space = space ∧
    ∃ frame ∈ record.frames, frame.kind = 1 ∧ v = frame.offset

def IsMinimum (candidates : UInt64 → Prop) (value : UInt64) : Prop :=
  candidates value ∧ ∀ v, candidates v → value ≤ v

private theorem of_min (best offset : UInt64) :
    IsMinimum (fun v => v = best ∨ v = offset) (min best offset) := by
  change IsMinimum _ (if best ≤ offset then best else offset)
  unfold IsMinimum
  split
  · exact ⟨Or.inl rfl, fun v eq => eq.elim (fun h => h ▸ UInt64.le_refl _) (fun h => h ▸ ‹best ≤ offset›)⟩
  · have reversed : offset ≤ best := by
      have h := ‹¬ best ≤ offset›
      simp only [UInt64.le_iff_toNat_le] at h ⊢
      omega
    exact ⟨Or.inr rfl, fun v eq => eq.elim
      (fun h => h ▸ reversed) (fun h => h ▸ UInt64.le_refl _)⟩

theorem frame_minimum (best : UInt64) (frames : List Frame) :
    IsMinimum (fun v => v = best ∨ ∃ f ∈ frames, f.kind = 1 ∧ v = f.offset)
      (frames.foldl frameMin best) := by
  induction frames generalizing best with
  | nil => simp [IsMinimum]
  | cons frame frames ih =>
    rw [List.foldl_cons]
    have rest := ih (frameMin best frame)
    by_cases crypto : frame.kind = 1
    · have selected := of_min best frame.offset
      rw [frameMin, if_pos (beq_iff_eq.mpr crypto)] at rest ⊢
      obtain ⟨present, lower⟩ := rest
      obtain ⟨known, below⟩ := selected
      constructor
      · rcases present with hb | ⟨f, mem, kind, eq⟩
        · rcases known with h | h
          · exact Or.inl (hb.trans h)
          · exact Or.inr ⟨frame, List.mem_cons_self, crypto, hb.trans h⟩
        · exact Or.inr ⟨f, List.mem_cons_of_mem _ mem, kind, eq⟩
      · intro v hv
        rcases hv with hv | ⟨f, mem, kind, eq⟩
        · exact UInt64.le_trans (lower _ (Or.inl rfl)) (below _ (Or.inl hv))
        · rcases List.mem_cons.mp mem with rfl | tail
          · exact UInt64.le_trans (lower _ (Or.inl rfl)) (below _ (Or.inr eq))
          · exact lower _ (Or.inr ⟨f, tail, kind, eq⟩)
    · rw [frameMin, if_neg (fun h => crypto (beq_iff_eq.mp h))] at rest ⊢
      simpa [IsMinimum, List.mem_cons, or_and_right, exists_or, and_assoc, crypto] using rest

theorem reference_minimum (space : UInt8) (sent : UInt64) (records : List Record) :
    IsMinimum (Candidates space sent records) (firstUnacked space sent records) := by
  induction records generalizing sent with
  | nil => simp [IsMinimum, Candidates, firstUnacked]
  | cons record records ih =>
    simp only [firstUnacked, List.foldl_cons]
    have selected : IsMinimum (Candidates space sent [record]) (recordMin space sent record) := by
      by_cases live : record.live = true <;> by_cases spaceEq : record.space = space <;>
        simp [Candidates, recordMin, live, spaceEq, IsMinimum] <;>
        simpa [IsMinimum] using frame_minimum sent record.frames
    obtain ⟨known, below⟩ := selected
    obtain ⟨present, lower⟩ := ih (recordMin space sent record)
    constructor
    · rcases present with hb | ⟨r, mem, live, spaceEq, found⟩
      · rcases known with h | ⟨r, mem, live, spaceEq, found⟩
        · exact Or.inl (hb.trans h)
        · have hr : r = record := List.mem_singleton.mp mem
          have ⟨f, fm, kind, eq⟩ := found
          cases hr
          exact Or.inr ⟨record, List.mem_cons_self, live, spaceEq, f, fm, kind, hb.trans eq⟩
      · exact Or.inr ⟨r, List.mem_cons_of_mem _ mem, live, spaceEq, found⟩
    · intro v hv
      rcases hv with hv | ⟨r, mem, live, spaceEq, found⟩
      · exact UInt64.le_trans (lower _ (Or.inl rfl)) (below _ (Or.inl hv))
      · rcases List.mem_cons.mp mem with rfl | tail
        · exact UInt64.le_trans (lower _ (Or.inl rfl))
            (below _ (Or.inr ⟨r, List.mem_singleton.mpr rfl, live, spaceEq, found⟩))
        · exact lower _ (Or.inr ⟨r, tail, live, spaceEq, found⟩)

theorem occupied_length (head count capacity : Nat) (slots : Nat → Record) :
    (occupied head count capacity slots).length = count := by simp [occupied]

theorem occupied_get (head count capacity : Nat) (slots : Nat → Record) (j : Nat)
    (inside : j < (occupied head count capacity slots).length) :
    (occupied head count capacity slots)[j] = slots ((head + j) % capacity) := by
  simp [occupied, List.getElem_range]

end Quic.CryptoUnacked
