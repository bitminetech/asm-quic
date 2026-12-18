import Proofs.QuicCertExtsPolicy

namespace Quic.CertExts
open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

/-- The accumulator contains identifiers in input order, and the byte
bounds of the first libp2p value if one has been seen. -/
structure ScanState where
  cursor : Nat
  seen : List Key
  result : Result

def ScanState.initial (start : Nat) : ScanState := ⟨start,[],reject⟩

def ScanState.add (s : ScanState) (item : Der.Value) (ext : Extension) : ScanState :=
  let stop := s.cursor + item.encoded.size
  ⟨stop, s.seen ++ [key ext],
    if s.result.found then s.result else if ext.oid == libp2pOid then
      ⟨true,stop - ext.value.size,stop⟩ else reject⟩

def walk (s : ScanState) : List Der.Value → Result
  | [] => if s.result.found then s.result else reject
  | item :: rest =>
    match readExtension item with
    | .error _ => reject
    | .ok ext =>
      if key ext ∈ s.seen ∨ allowed ext = false then reject
      else walk (s.add item ext) rest

def finish (s : ScanState) (items : List Der.Value) (xs : List Extension) : Result :=
  if (s.seen ++ xs.map key).Nodup ∧ xs.all allowed then
    if s.result.found then s.result else locate s.cursor items xs
  else reject

private theorem snoc {xs : List Key} {x : Key} (hn : xs.Nodup) :
    (xs ++ [x]).Nodup ↔ x ∉ xs := by
  simp [List.nodup_append, hn]
  exact ⟨fun h m => h x m rfl, fun h a m eq => h (eq ▸ m)⟩

private theorem finish_cons (s : ScanState) (item : Der.Value) (rest : List Der.Value)
    (ext : Extension) (xs : List Extension) (hn : s.seen.Nodup) :
    finish s (item :: rest) (ext :: xs) =
      if key ext ∈ s.seen ∨ allowed ext = false then reject
      else finish (s.add item ext) rest xs := by
  have shape : s.seen ++ (ext :: xs).map key = (s.seen ++ [key ext]) ++ xs.map key := by simp
  unfold finish
  rw [shape, List.all_cons]
  by_cases dup : key ext ∈ s.seen
  · have bad : ¬ ((s.seen ++ [key ext]) ++ xs.map key).Nodup := by
      intro good
      exact (snoc hn).mp (List.nodup_append.mp good).1 dup
    simp only [dup, bad, false_and, true_or, if_false, if_true]
  cases policy : allowed ext
  · simp
  · simp only [dup, false_or, Bool.true_eq_false, if_false, Bool.true_and, ScanState.add]
    cases old : s.result.found <;> cases flag : ext.oid == libp2pOid <;>
      simp [locate,old,flag,reject]

theorem walk_spec (s : ScanState) (items : List Der.Value) (hn : s.seen.Nodup) :
    walk s items =
      match items.mapM readExtension with
      | .error _ => reject
      | .ok xs => finish s items xs := by
  induction items generalizing s with
  | nil =>
    change walk s [] = finish s [] []
    simp [walk,finish,locate,hn]
  | cons a rest ih =>
    rw [walk, List.mapM_cons]
    cases step : readExtension a with
    | error => rfl
    | ok ext =>
      dsimp only
      by_cases blocked : key ext ∈ s.seen ∨ allowed ext = false
      · rw [if_pos blocked]
        cases tail : rest.mapM readExtension with
        | error => rfl
        | ok xs =>
          change reject = finish s (a :: rest) (ext :: xs)
          rw [finish_cons _ _ _ _ _ hn, if_pos blocked]
      · have uniq : (s.add a ext).seen.Nodup := (snoc hn).mpr (fun h => blocked (.inl h))
        rw [if_neg blocked, ih _ uniq]
        cases tail : rest.mapM readExtension with
        | error => rfl
        | ok xs =>
          change finish (s.add a ext) rest xs = finish s (a :: rest) (ext :: xs)
          rw [finish_cons _ _ _ _ _ hn, if_neg blocked]

theorem checked_eq (start : Nat) (items : List Der.Value) :
    checked start items = walk (.initial start) items := by
  rw [walk_spec _ _ (by simp [ScanState.initial])]
  unfold checked
  cases items.mapM readExtension <;> simp [ScanState.initial,finish,accept,reject]

end Quic.CertExts
