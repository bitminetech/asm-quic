import Expected.QuicTPIntLinked

namespace Quic.TPInt.Linked

theorem binding_equal : BindingExpected := by
  intro profile
  cases profile <;> refine ⟨rfl, rfl, rfl, ?_⟩ <;>
    intro edge member <;> simp only [sites, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member <;>
    rcases member with h | h | h | h | h | h | h | h | h | h <;> subst edge <;> unfold edgeMatches <;> decide

end Quic.TPInt.Linked
