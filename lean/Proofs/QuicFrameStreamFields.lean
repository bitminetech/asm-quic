import Proofs.QuicFrameStreamDecode
import Proofs.QuicV3Decode

namespace Quic.FrameStream

open EthLib.Networking.Quic
open Quic.Vget (Word)

set_option maxHeartbeats 1200000

/-- Exactly the three ways a field can complete. The skipped case uses
no packet bytes. A truncated field never reads past the first byte. -/
inductive Scan (f : V3.Bytes) (base : Word) (stop i : Nat) :
    Bool → Option (Varint × Nat) → Prop
  | absent : Scan f base stop i false (some (⟨0,by decide⟩,i))
  | short (bad : stop < i + V3.span f base i) : Scan f base stop i true none
  | read (v : Varint) (fits : i + V3.span f base i ≤ stop)
      (val : BitVec.ofNat 64 v.val = V3.value f base i)
      (raw : Varint.decodeList (V3.slice f base i stop) =
        .ok (v,V3.slice f base (i+V3.span f base i) stop)) :
      Scan f base stop i true (some (v,i+V3.span f base i))

variable {f : V3.Bytes} {base : Word} {stop i : Nat} {present : Bool}

theorem scan (f : V3.Bytes) (base : Word) (stop i : Nat) (cap : stop < 2^64)
    (present : Bool) : ∃ result, Scan f base stop i present result := by
  cases present
  · exact ⟨_,.absent⟩
  by_cases fit : i + V3.span f base i ≤ stop
  · obtain ⟨v,ok,val⟩ := V3.step f base i stop cap fit
    unfold Vget.reference at ok
    cases raw : Varint.decodeList (V3.slice f base i stop) with
    | error e => rw [raw] at ok; contradiction
    | ok p =>
      obtain ⟨a,r⟩ := p
      rw [raw] at ok
      simp only [Except.ok.injEq,Prod.mk.injEq] at ok
      rw [← ok.2.1] at val
      rw [ok.2.2] at raw
      exact ⟨_,.read a fit val raw⟩
  exact ⟨_,.short (Nat.lt_of_not_ge fit)⟩

theorem Scan.truncated (h : Scan f base stop i present none) (cap : stop < 2^64) :
    ∃ e, Varint.decodeList (V3.slice f base i stop) = .error e := by
  cases h with
  | short bad =>
    have fail := V3.short f base i stop cap bad
    unfold Vget.reference at fail
    split at fail
    · exact ⟨_,by assumption⟩
    · contradiction

theorem Scan.missing (h : Scan f base stop i present none) (cap : stop < 2^64) :
    field present (V3.slice f base i stop) = none := by
  obtain ⟨_,bad⟩ := h.truncated cap
  cases h
  simp [field,bad]

theorem Scan.fieldValue {v : Varint} {j : Nat} (h : Scan f base stop i present (some (v,j))) :
    field present (V3.slice f base i stop) = some (v.val,V3.slice f base j stop) := by
  cases h with
  | absent => rfl
  | read v fits val raw => simp [field,raw]

theorem Scan.bounds {v : Varint} {j : Nat} (h : Scan f base stop i present (some (v,j)))
    (atEnd : i ≤ stop) : i ≤ j ∧ j ≤ stop ∧ j ≤ i+8 := by
  have size := V3.size f base i
  cases h <;> omega

theorem sliceLength (f : V3.Bytes) (base : Word) (i stop : Nat) (cap : stop < 2^64) :
    (V3.slice f base i stop).length = stop-i := by
  simp only [V3.slice,Vget.wireBytes,List.length_map,List.length_range,BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem fieldResult {id off len : Varint} {j k l : Nat} {a b fin : Bool}
    (cap : stop < 2^64) (start : i ≤ stop)
    (x : Scan f base stop i true (some (id,j)))
    (y : Scan f base stop j a (some (off,k)))
    (z : Scan f base stop k b (some (len,l))) :
    fields stop a b fin (V3.slice f base i stop) =
      if len.val ≤ stop-l then
        some ⟨id,off.val,l,if b then len.val else stop-l,fin⟩ else none := by
  have endOK := (z.bounds (y.bounds (x.bounds start).2.1).2.1).2.1
  cases x with
  | read _ _ _ raw =>
    simp only [fields,raw,y.fieldValue,finish,z.fieldValue,Option.bind_some,
      bind,Option.bind,sliceLength _ _ _ _ cap,Nat.sub_sub_self endOK]

theorem payloadBounds (q : Request) (h : Header)
    (cap : q.stop < 2^64) (start : q.first ≤ q.stop) (lo : 8 ≤ q.kind) (hi : q.kind < 16)
    (parsed : parse q.stop q.kind (V3.slice f base q.first q.stop) = some h) :
    q.first < h.cursor ∧ h.cursor ≤ q.first+24 ∧ h.next ≤ q.stop ∧
    h.base % 8 = 0 ∧ h.base + h.skip = h.cursor ∧ h.skip ≤ 7 ∧
    h.base + (h.skip+h.count) ≤ q.stop := by
  rw [decode lo hi] at parsed
  obtain ⟨r,x⟩ := scan f base q.stop q.first cap true
  match r with
  | none =>
    obtain ⟨_,fail⟩ := x.truncated cap
    simp [fields,fail] at parsed
  | some (id,j) =>
    obtain ⟨s,y⟩ := scan f base q.stop j cap (bit q.kind 4)
    match s with
    | none =>
      have fail := y.missing cap
      cases x with
      | read _ _ _ raw => simp [fields,raw,fail] at parsed
    | some (off,k) =>
      obtain ⟨t,z⟩ := scan f base q.stop k cap (bit q.kind 2)
      match t with
      | none =>
        have fail := z.missing cap
        cases x with
        | read _ _ _ raw => simp [fields,raw,y.fieldValue,finish,fail] at parsed
      | some (len,l) =>
        have u := x.bounds start
        have v := y.bounds u.2.1
        have w := z.bounds v.2.1
        have pos : q.first < j := by
          have sz := V3.size f base q.first
          cases x <;> omega
        rw [fieldResult cap start x y z] at parsed
        split at parsed
        · cases parsed
          simp only [Header.base,Header.next,Header.skip]
          split <;> omega
        · contradiction

end Quic.FrameStream
