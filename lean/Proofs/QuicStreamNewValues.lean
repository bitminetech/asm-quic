import Proofs.QuicStreamNewFrame

namespace Quic.StreamNew

open Quic.HeapAlloc Quic.HeapFree
open Quic.StreamDropRx (readLE_bound)

variable {l : Layout} {m r : Bytes} {i n : Nat} {xs : List Nat}

theorem values (b : StreamFree.Bounds l.base n) (ok : i < l.count) (m r : Bytes)
    (w : Write) (hw : w ∈ fields l m (decode r) i) :
    w.width = 8 ∧ w.value < 256 ^ 8 := by
  refine ⟨(field_zone hw).1, ?_⟩
  have owner : l.owner < 65536 := Nat.lt_trans b.ownerBound b.connBound
  have streams : l.count ≤ 1048576 := b.streamBound
  have gen := readLE_bound m l.base.conn 4
  simp only [fields, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    dsimp only [decode, credit, noBlock]
  · omega
  · omega
  · exact readLE_bound _ _ _
  · exact readLE_bound _ _ _
  · exact readLE_bound _ _ _
  · split <;> decide
  · exact readLE_bound _ _ _
  · decide
  · exact readLE_bound _ _ _
  · omega

theorem separation (b : StreamFree.Bounds l.base n) (i : Nat) (m r : Bytes) :
    (fields l m (decode r) i).Pairwise Carve.apart := by
  have high := root_before b i
  simp [fields, List.pairwise_cons, Carve.apart]
  repeat' apply And.intro
  all_goals omega

theorem preserved {w : Write} {ws : List Write} (ok : ws.Pairwise Carve.apart)
    (hw : w ∈ ws) : ∀ x ∈ ws, Carve.apart w x ∨ w = x := by
  intro x hx
  induction ws with
  | nil => cases hw
  | cons y ys ih =>
    obtain ⟨diff, pair⟩ := List.pairwise_cons.mp ok
    rcases List.mem_cons.mp hw with rfl|wm
    · rcases List.mem_cons.mp hx with rfl|xm
      · exact .inr rfl
      · exact .inl (diff _ xm)
    · rcases List.mem_cons.mp hx with rfl|xm
      · exact .inl (Or.symm (diff _ wm))
      · exact ih pair wm xm

theorem exact_value (b : StreamFree.Bounds l.base n) (ok : i < l.count) (m r : Bytes)
    (w : Write) (hw : w ∈ fields l m (decode r) i) :
    readLE (install l m r i) w.offset w.width = w.value := by
  apply Carve.maintained (reserve l m i) _ (preserved (separation b i m r) hw) (.inr hw)
  intro x hx
  obtain ⟨width, fits⟩ := values b ok m r x hx
  exact ⟨Or.inr width, by rw [width]; exact fits⟩

end Quic.StreamNew
