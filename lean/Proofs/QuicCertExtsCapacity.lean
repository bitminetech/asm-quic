import Proofs.QuicCertExtsCursor

namespace Quic.CertExts
open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

theorem sizes {i : ByteArray} {p : Nat} {h : Der.Header}
    (lim : i.size ≤ 2048) (e : next i p = some h) :
    (h.value i).encoded.size = h.stop - p ∧
    (h.value i).content.size = h.stop - h.start := by
  have b := next_bounds lim e
  simp only [Der.Header.value,ByteArray.size_extract,Nat.min_eq_left b.2.2.2,b.1,and_self]

theorem data_size {o : Der.Value} {b : Bool} {i : ByteArray} {p : Nat} {ext : Extension}
    (lim : i.size ≤ 2048) (e : dataField o b i p = some ext) :
    p + 2 + ext.value.size ≤ i.size := by
  unfold dataField at e
  cases r : next i p with
  | none => rw [r] at e; contradiction
  | some h =>
    have size := sizes lim r
    have bound := next_bounds lim r
    rw [r,Option.bind_some] at e
    split at e
    · cases e
      dsimp only
      omega
    · contradiction

theorem after_size {o : Der.Value} {i : ByteArray} {p : Nat} {ext : Extension}
    (lim : i.size ≤ 2048) (e : afterOID o i p = some ext) :
    0 < o.content.size ∧ p + 2 + ext.value.size ≤ i.size := by
  unfold afterOID at e
  split at e
  · rename_i ok
    have len : 0 < o.content.size := by
      simp only [oidOK,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at ok
      omega
    refine ⟨len,?_⟩
    cases r : next i p with
    | none => rw [r] at e; contradiction
    | some h =>
      have size := sizes lim r
      have bound := next_bounds lim r
      rw [r,Option.bind_some] at e
      split at e
      · split at e
        · have more := data_size lim e
          omega
        · contradiction
      · split at e
        · cases e
          dsimp only
          omega
        · contradiction
  · contradiction

theorem item_size {v : Der.Value} {ext : Extension} (lim : v.content.size ≤ 2048)
    (e : parseItem v = some ext) : 5 + ext.value.size ≤ v.content.size := by
  unfold parseItem at e
  split at e
  · cases r : next v.content 0 with
    | none => rw [r] at e; contradiction
    | some o =>
      rw [r,Option.bind_some] at e
      have enough := after_size lim e
      have size := sizes lim r
      have bound := next_bounds lim r
      omega
  · contradiction

/-- The four-byte table entry is allocated only after the shortest possible
Extension (two headers, one identifier byte and an OCTET STRING header) fits. -/
theorem table_space {i : ByteArray} {p : Nat} {h : Der.Header} {ext : Extension}
    {s : ScanState} (lim : i.size ≤ 2048) (r : next i p = some h)
    (e : parseItem (h.value i) = some ext) (used : s.seen.length * 7 ≤ p) :
    s.seen.length < 292 ∧ 96 + 4 * s.seen.length + 4 ≤ 1264 ∧
    (s.add (h.value i) ext).seen.length * 7 ≤ h.stop ∧
    p + 7 + ext.value.size ≤ h.stop := by
  have size := sizes lim r
  have bound := next_bounds lim r
  have enough := item_size (by omega) e
  simp only [ScanState.add,List.length_append,List.length_singleton]
  omega

theorem advance {i : ByteArray} {p : Nat} {h : Der.Header} (ext : Extension)
    (s : ScanState) (base : Nat) (lim : i.size ≤ 2048) (r : next i p = some h)
    (atCursor : s.cursor = base + p) :
    (s.add (h.value i) ext).cursor = base + h.stop := by
  have size := sizes lim r
  have bound := next_bounds lim r
  simp only [ScanState.add]
  omega

end Quic.CertExts
