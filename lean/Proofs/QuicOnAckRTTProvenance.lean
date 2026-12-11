import Expected.QuicOnAckRTTProvenance

namespace Quic.OnAck.RTTProvenance

private theorem candidateProperties {ack : Ack} {largest : Nat} {rows : List Row} {row : Row}
    (found : historyCandidate ack largest rows = some row) :
    row ∈ rows ∧ row.acknowledged = false ∧ row.knownNonEliciting = true ∧
      ack.covers row.space row.number = true ∧ row.number = largest ∧
      (retireRow ack row).acknowledged = true := by
  unfold historyCandidate at found
  have member := List.mem_of_find?_eq_some found
  have eligible := List.find?_some found
  simp only [Row.freshlyCovered, Row.pending, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at eligible
  obtain ⟨⟨⟨fresh, provenance⟩, coverage⟩, number⟩ := eligible
  exact ⟨member, fresh, provenance, coverage, number, by simp [retireRow, coverage]⟩

theorem history_projection : HistoryProjectionExpected := by
  refine ⟨?_, ?_, ?_⟩
  · intro ack largest rows row found
    exact candidateProperties found
  · intro ring rows ack
    unfold retainedSent
    rw [List.filter_append, List.any_append]
    have noneEliciting (xs : List Row) :
        ((xs.map Row.packet).filter (fun p => ack.covers p.packet.space p.packet.number)).any
          (·.packet.ackEliciting) = false := by
      induction xs with
      | nil => rfl
      | cons row rest ih =>
        simp only [List.map_cons, List.filter_cons]
        split <;> simp [Row.packet, ih]
    rw [noneEliciting, Bool.or_false]
  · intro ring rows ack largest row found absent
    obtain ⟨member, fresh, provenance, coverage, _, _⟩ := candidateProperties found
    apply List.mem_filter.mpr
    refine ⟨List.mem_append_right ring (List.mem_map.mpr ⟨row, ?_, rfl⟩), coverage⟩
    exact List.mem_filter.mpr ⟨member, by simp [Row.pending, fresh, provenance, absent]⟩

end Quic.OnAck.RTTProvenance
