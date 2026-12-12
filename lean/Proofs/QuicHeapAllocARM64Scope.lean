import Proofs.QuicHeapAllocARM64Select

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

theorem plain_permitted {p : Buffers} (leases : Leases p image.length 0) (i : Fin words.length) :
    permitted p image.length 0 (plain p.entry i.val) :=
  ⟨codeFits leases i, trivial⟩

theorem scan_prefix_permitted {p : Buffers} (leases : Leases p image.length 0)
    {order : Nat} (orderBound : order < 64) (extent : fixedBytes ≤ p.extent) :
    ∀ e ∈ scanPrefix p.entry (p.state + BitVec.ofNat 64 (headField order)),
      permitted p image.length 0 e := by
  intro e mem
  simp only [scanPrefix, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨codeFits leases ⟨16, by decide⟩,
      Or.inl (stateFits leases (Nat.le_trans (head_fits orderBound) extent) (by decide))⟩
  · exact plain_permitted leases ⟨17, by decide⟩
  · exact plain_permitted leases ⟨18, by decide⟩

theorem scan_events_permitted {p : Buffers} (leases : Leases p image.length 0)
    {count first : Nat} (orderBound : first + count < 64) (extent : fixedBytes ≤ p.extent) :
    ∀ e ∈ scanEvents p first count, permitted p image.length 0 e := by
  induction count generalizing first with
  | zero => simp [scanEvents]
  | succ count ih =>
    intro e mem
    simp only [scanEvents, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (h | rfl | rfl | rfl | rfl | rfl) | later
    · exact scan_prefix_permitted leases (by omega) extent _ h
    · exact plain_permitted leases ⟨19, by decide⟩
    · exact plain_permitted leases ⟨20, by decide⟩
    · exact plain_permitted leases ⟨21, by decide⟩
    · exact plain_permitted leases ⟨22, by decide⟩
    · exact plain_permitted leases ⟨23, by decide⟩
    · exact ih (by omega) e later

theorem scan_to_permitted {p : Buffers} (leases : Leases p image.length 0)
    {want order : Nat} (hi : order < 64) (extent : fixedBytes ≤ p.extent) :
    ∀ e ∈ scanTo p want order, permitted p image.length 0 e := by
  intro e mem
  by_cases h : want ≤ order
  · rw [scanTo, List.mem_append] at mem
    exact mem.elim (scan_events_permitted leases (by omega) extent e)
      (scan_prefix_permitted leases hi extent e)
  · rw [scanTo, show order - want = 0 by omega, scanEvents, List.nil_append] at mem
    exact scan_prefix_permitted leases hi extent e mem

theorem order_trace_permitted {p : Buffers} (leases : Leases p image.length 0) (count : Nat) :
    ∀ e ∈ orderTrace p.entry count, permitted p image.length 0 e := by
  induction count with
  | zero =>
    intro e mem
    simp only [orderTrace, List.replicate_zero, List.flatten_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact plain_permitted leases ⟨8, by decide⟩
    · exact plain_permitted leases ⟨9, by decide⟩
  | succ count ih =>
    intro e mem
    have eq : orderTrace p.entry (count + 1) =
        [plain p.entry 8, plain p.entry 9, plain p.entry 10, plain p.entry 11, plain p.entry 12] ++
        orderTrace p.entry count := by
      simp only [orderTrace, List.replicate_succ, List.flatten_cons, List.append_assoc]
    rw [eq, List.mem_append] at mem
    rcases mem with first | rest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl | rfl
      · exact plain_permitted leases ⟨8, by decide⟩
      · exact plain_permitted leases ⟨9, by decide⟩
      · exact plain_permitted leases ⟨10, by decide⟩
      · exact plain_permitted leases ⟨11, by decide⟩
      · exact plain_permitted leases ⟨12, by decide⟩
    · exact ih e rest

theorem entry_trace_permitted {p : Buffers} (leases : Leases p image.length 0)
    (extent : fixedBytes ≤ p.extent) :
    ∀ e ∈ entryTrace p, permitted p image.length 0 e := by
  intro e mem
  simp only [entryTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact ⟨codeFits leases ⟨0, by decide⟩, Or.inl (stateFits leases (show 952 + 8 ≤ p.extent by unfold fixedBytes at extent; omega) (by decide))⟩
  · exact ⟨codeFits leases ⟨1, by decide⟩, Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩
  · exact plain_permitted leases ⟨2, by decide⟩
  · exact plain_permitted leases ⟨3, by decide⟩
  · exact plain_permitted leases ⟨4, by decide⟩

theorem regular_trace_permitted {p : Buffers} (leases : Leases p image.length 0)
    (extent : fixedBytes ≤ p.extent) (want : Nat) :
    ∀ e ∈ entryTrace p ++ [plain p.entry 5, plain p.entry 6, plain p.entry 7] ++
        orderTrace p.entry (want - 6) ++ [plain p.entry 13, plain p.entry 14, plain p.entry 15],
      permitted p image.length 0 e := by
  intro e mem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with ((front | rfl | rfl | rfl) | order) | rfl | rfl | rfl
  · exact entry_trace_permitted leases extent _ front
  · exact plain_permitted leases ⟨5, by decide⟩
  · exact plain_permitted leases ⟨6, by decide⟩
  · exact plain_permitted leases ⟨7, by decide⟩
  · exact order_trace_permitted leases _ _ order
  · exact plain_permitted leases ⟨13, by decide⟩
  · exact plain_permitted leases ⟨14, by decide⟩
  · exact plain_permitted leases ⟨15, by decide⟩

theorem empty_tail_permitted {p : Buffers} (leases : Leases p image.length 0) :
    ∀ e ∈ emptyTail p, permitted p image.length 0 e := by
  intro e mem
  simp only [emptyTail, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact plain_permitted leases ⟨54, by decide⟩
  · exact ⟨codeFits leases ⟨55, by decide⟩, Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · exact plain_permitted leases ⟨56, by decide⟩
  · exact plain_permitted leases ⟨57, by decide⟩

theorem order_trace_length (base : Word) (count : Nat) :
    (orderTrace base count).length = 5 * count + 2 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have eq : orderTrace base (count + 1) =
        [plain base 8, plain base 9, plain base 10, plain base 11, plain base 12] ++
        orderTrace base count := by
      simp only [orderTrace, List.replicate_succ, List.flatten_cons, List.append_assoc]
    rw [eq, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

theorem scan_events_length (p : Buffers) (first count : Nat) :
    (scanEvents p first count).length = 8 * count := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    simp only [scanEvents, List.length_append, scanPrefix, List.length_cons, List.length_nil, ih]
    omega

theorem scan_to_length (p : Buffers) (want order : Nat) :
    (scanTo p want order).length = 8 * (order - want) + 3 := by
  rw [scanTo, List.length_append, scan_events_length]
  rfl

end Quic.HeapAlloc.ARM64
