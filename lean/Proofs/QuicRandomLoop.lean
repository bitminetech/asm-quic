import Expected.QuicRandomLoop
import Proofs.QuicRandomReference

namespace Quic.Random.Loop

variable {S E : Type} {m l : Loop S E}
variable {s t u : S} {off n : Nat} {log : List E} {ev : E}

theorem splitAt (m : Loop S E) (s : S) (off n k : Nat) (small : k ≤ n) :
    m.segment s off n = m.segment s off k ++ m.segment s (off+k) (n-k) := by
  have h : List.range n = List.range k ++ (List.range (n-k)).map (k+·) := by
    simpa only [Nat.add_sub_of_le small] using (show List.range (k+(n-k)) = List.range k ++ (List.range (n-k)).map (k+·) from List.range_add)
  simp only [segment,h,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

theorem stop (h : m.head off 0 s) : m.Result off 0 s [] s := by
  refine ⟨.nil _,h,rfl,?_,fun _ _ => rfl,?_⟩
  · rw [empty]
  · simp [segment,empty]

theorem One.thenRun (h : m.One off n s ev t) (pos : 0 < n)
    (tail : m.Result (off+min 32 n) (n-min 32 n) t log u) :
    m.Result off n s (ev::log) u := by
  have fit : min 32 n ≤ n := by omega
  have saved : m.segment u off (min 32 n) = m.segment t off (min 32 n) := by
    apply List.map_congr_left
    intro i hi
    exact tail.prefixKept _ (Nat.add_lt_add_left (List.mem_range.mp hi) _)
  refine ⟨.cons h.run tail.run,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.add_assoc,Nat.add_sub_of_le fit] using tail.done
  · rw [List.length_cons,tail.rounds]
    exact (decrease pos).symm
  · rw [tail.counter,h.increment,more _ _ pos]
  · intro i hi
    exact (tail.prefixKept _ (by omega)).trans (h.prefixKept _ hi)
  · rw [splitAt m u off n _ fit,saved,h.emitted,tail.output,h.increment,more _ _ pos]

theorem paired
    (step : ∀ off n a b, 0 < n → m.head off n a → l.head off n b →
      ∃ ev t u, m.One off n a ev t ∧ l.One off n b ev u)
    (ha : m.head off n s) (hb : l.head off n t) :
    ∃ log x y, m.Result off n s log x ∧ l.Result off n t log y := by
  induction n using Nat.strongRecOn generalizing off s t with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨[],s,t,stop ha,stop hb⟩
    have pos : 0 < n := by omega
    obtain ⟨ev,a,b,left,right⟩ := step _ _ _ _ pos ha hb
    obtain ⟨tail,u,v,x,y⟩ := ih (n-min 32 n) (by omega) left.next right.next
    exact ⟨ev::tail,u,v,left.thenRun pos x,right.thenRun pos y⟩

#print axioms paired
end Quic.Random.Loop
