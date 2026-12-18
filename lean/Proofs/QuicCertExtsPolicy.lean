import Reference.QuicCertExts
import Std.Data.TreeSet.Lemmas

namespace Quic.CertExts
open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

abbrev Key := List UInt8
def key (x : Extension) : Key := x.oid.data.toList

private def later (xs : List Key) : Std.TreeSet Key × Option Key :=
  xs.foldr (init := ((∅ : Std.TreeSet Key), (none : Option Key))) fun x (seen, found) =>
    (seen.insert x, if seen.contains x then some x else found)

private theorem later_eq (xs : List Key) :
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

theorem unique_iff (xs : List Key) : EthLib.Base.firstRepeated xs = none ↔ xs.Nodup :=
  (later_eq xs).2

def accept (start : Nat) (items : List Der.Value) (xs : List Extension) : Result :=
  if (xs.map key).Nodup ∧ xs.all allowed then locate start items xs else reject

def checked (start : Nat) (items : List Der.Value) : Result :=
  match items.mapM readExtension with
  | .error _ => reject
  | .ok xs => accept start items xs

def fromOuter (input : ByteArray) : Result :=
  match der (Der.exact 0x30 input) with
  | .error _ => reject
  | .ok outer =>
    match fields 0x30 outer with
    | .error _ => reject
    | .ok items => checked (input.size - outer.content.size) items

theorem reference_eq (input : ByteArray) : reference input = fromOuter input := by
  unfold reference scan readTail fromOuter
  simp only [show (0xa3 : UInt8) ≠ 0x81 by decide, show (0xa3 : UInt8) ≠ 0x82 by decide,
    if_false, pure, Pure.pure, Except.pure, bind, Bind.bind, Except.bind,
    EthLib.Base.ensure, and_self, if_true]
  cases outer : der (Der.exact 0x30 input) with
  | error => rfl
  | ok v =>
    dsimp only
    cases values : fields 0x30 v with
    | error => rfl
    | ok items =>
      dsimp only
      cases items with
      | nil => rfl
      | cons a rest =>
        unfold checked
        simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, if_true]
        cases exts : (a :: rest).mapM readExtension with
        | error => rfl
        | ok xs =>
          dsimp only
          unfold accept
          simp only [← unique_iff]
          cases dup : EthLib.Base.firstRepeated (xs.map (·.oid.data.toList)) <;>
            cases ok : xs.all allowed
          all_goals
            change EthLib.Base.firstRepeated (xs.map key) = _ at dup
            simp only [dup, ok, Bool.false_eq_true, if_false, if_true, and_true, and_false, reduceCtorEq] <;> rfl

end Quic.CertExts
