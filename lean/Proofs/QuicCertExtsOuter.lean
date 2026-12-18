import Proofs.QuicCertExtsNext

namespace Quic.CertExts
open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

def remaining (s : ScanState) (i : ByteArray) (p : Nat) : Result :=
  match siblings i p with
  | none => reject
  | some items => walk s items

theorem remaining_end (s : ScanState) (i : ByteArray) :
    remaining s i i.size = if s.result.found then s.result else reject := by
  rw [remaining,siblings_end]
  rfl

def consume (s : ScanState) (i : ByteArray) (h : Der.Header) : Result :=
  let v := h.value i
  match readExtension v with
  | .error _ => reject
  | .ok ext =>
    if key ext ∈ s.seen ∨ allowed ext = false then reject
    else remaining (s.add v ext) i h.stop

theorem remaining_step (s : ScanState) (i : ByteArray) (p : Nat)
    (lim : i.size ≤ 2048) (lt : p < i.size) :
    remaining s i p =
      match next i p with
      | none => reject
      | some h => consume s i h := by
  rw [remaining,siblings_step _ _ lim lt]
  cases next i p with
  | none => rfl
  | some h =>
    simp only [Option.bind_some,consume,remaining]
    cases siblings i h.stop with
    | some items => exact walk.eq_2 _ _ _
    | none =>
      cases readExtension (h.value i) with
      | error => rfl
      | ok ext => simp

def outer (i : ByteArray) : Result :=
  match next i 0 with
  | none => reject
  | some h =>
    if h.tag = 0x30 ∧ h.stop = i.size then
      remaining (.initial h.start) (h.value i).content 0
    else reject

theorem fields_eq (v : Der.Value) (t : v.tag = 0x30) :
    (fields 0x30 v).toOption = siblings v.content 0 := by
  unfold fields
  simp only [EthLib.Base.ensure,t,if_true,bind,Except.bind]
  unfold der Der.children siblings
  cases Der.headers v.content 0 v.content.size <;> rfl

theorem exact_eq (i : ByteArray) (lim : i.size ≤ 2048) :
    (der (Der.exact 0x30 i)).toOption =
      (next i 0).bind fun h => if h.tag = 0x30 ∧ h.stop = i.size then some (h.value i)
        else none := by
  rw [next_eq _ _ lim]
  unfold Der.exact Der.readTag Der.read Der.readAt
  cases e : Der.headerAt i 0 i.size with
  | error => rfl
  | ok h =>
    have b := bounds e
    have empty : (i.extract h.stop i.size).isEmpty = true ↔ h.stop = i.size := by
      simp [ByteArray.isEmpty,ByteArray.size_extract]
      omega
    simp only [bind,Except.bind,pure,Except.pure,Except.toOption,Option.bind_some]
    simp only [show (h.value i).tag = h.tag from rfl]
    by_cases tag : h.tag = 0x30
    · simp only [tag,if_true,true_and,empty]
      by_cases last : h.stop = i.size <;> simp only [last,if_true,if_false] <;> rfl
    · simp only [tag,if_false,false_and]
      rfl

theorem reference_outer (i : ByteArray) (lim : i.size ≤ 2048) :
    reference i = outer i := by
  rw [reference_eq]
  have spec := exact_eq i lim
  unfold fromOuter outer
  cases e : next i 0 with
  | none =>
    rw [e] at spec
    cases f : der (Der.exact 0x30 i) <;> simp only [f,Except.toOption,Option.bind_none,reduceCtorEq] at spec
    rfl
  | some h =>
    have b := next_bounds lim e
    rw [e] at spec
    simp only [Option.bind_some] at spec
    dsimp only
    by_cases good : h.tag = 0x30 ∧ h.stop = i.size
    · rw [if_pos good]
      rw [if_pos good] at spec
      cases f : der (Der.exact 0x30 i) with
      | error => rw [f] at spec; contradiction
      | ok x =>
        rw [f] at spec
        have eq : x = h.value i := Option.some.inj spec
        subst x
        have len : i.size - (h.value i).content.size = h.start := by
          simp only [Der.Header.value,ByteArray.size_extract]
          omega
        dsimp only
        rw [len,remaining,← fields_eq _ good.1]
        cases fields 0x30 (h.value i) with
        | error => rfl
        | ok items => exact checked_eq h.start items
    · rw [if_neg good]
      rw [if_neg good] at spec
      cases f : der (Der.exact 0x30 i) <;> simp only [f,Except.toOption,reduceCtorEq] at spec
      rfl

end Quic.CertExts
