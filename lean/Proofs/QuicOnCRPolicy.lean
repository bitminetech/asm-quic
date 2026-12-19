import Reference.QuicOnCR
import Std.Data.TreeSet.Lemmas

namespace Quic.OnCR
open EthLib.Networking.Quic.Tls Wire

private def later (xs : List CodePoint) : Std.TreeSet CodePoint × Option CodePoint :=
  xs.foldr (init := ((∅ : Std.TreeSet CodePoint), (none : Option CodePoint))) fun x (seen, found) =>
    (seen.insert x, if seen.contains x then some x else found)

private theorem later_eq (xs : List CodePoint) :
    (∀ x, x ∈ (later xs).1 ↔ x ∈ xs) ∧ ((later xs).2 = none ↔ xs.Nodup) := by
  induction xs with
  | nil => simp [later]
  | cons x xs ih =>
    change (∀ y, y ∈ (later xs).1.insert x ↔ y ∈ x :: xs) ∧
      ((if (later xs).1.contains x then some x else (later xs).2) = none ↔ (x :: xs).Nodup)
    constructor
    · intro y
      rw [Std.TreeSet.mem_insert, Std.LawfulEqOrd.compare_eq_iff_eq, ih.1, List.mem_cons, eq_comm]
    · rw [List.nodup_cons, ← ih.1 x, ← ih.2, ← Std.TreeSet.contains_iff_mem]
      cases (later xs).1.contains x <;> simp

theorem unique_iff (xs : List CodePoint) : EthLib.Base.firstRepeated xs = none ↔ xs.Nodup :=
  (later_eq xs).2


theorem uniqueExtensions_iff (xs : List Extension) :
    uniqueExtensions xs = true ↔ (xs.map Extension.kind).Nodup := by
  simp [uniqueExtensions, unique_iff]

def forbidden (n : Nat) : Bool :=
  decide (n ≤ 57) && (0x20a3e000039c403 : Nat).testBit n

theorem placement (x : CodePoint) :
    Handshake.allowedExtension .certificateRequest x = !forbidden x.val := by
  rcases x with ⟨n,h⟩
  by_cases hn : n ≤ 57
  · have table : ∀ i : Fin 58,
        Handshake.allowedExtension .certificateRequest ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = !forbidden i.val := by
      decide +kernel
    exact table ⟨n, by omega⟩
  · simp only [forbidden, hn, decide_false, Bool.false_and, Bool.not_false]
    unfold Handshake.allowedExtension
    dsimp only
    split
    · rfl
    · rename_i _ _ he
      split at he <;> first | contradiction | omega

end Quic.OnCR
