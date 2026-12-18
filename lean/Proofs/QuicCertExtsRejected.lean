import Proofs.QuicCertExtsAdvance

namespace Quic.CertExts.Registered
open EthLib.Serialization
variable {body : Input} {pos : Nat} {item oid : Der.Header}

theorem Piece.duplicate (h : Piece body pos item oid) (st : ScanState)
    (dup : (selectKey item oid body).content.data.toList ∈ st.seen) :
    consume st body item = reject := by
  rw [consume_eq _ _ _ h.size]
  cases e : parseItem (item.value body) with
  | none => rfl
  | some ext =>
    have mem : key ext ∈ st.seen := by
      unfold key;rw [afterKey (h.parse.symm.trans e)];exact dup
    simp [mem]

theorem Piece.invalid (h : Piece body pos item oid) (st : ScanState)
    (bad : ¬ oidOK (selectKey item oid body) = true) : consume st body item = reject := by
  rw [consume_eq _ _ _ h.size,h.parse,afterOID,if_neg bad]

theorem Piece.wrongTag (h : Piece body pos item oid) (st : ScanState)
    (bad : oid.tag ≠ 6) : consume st body item = reject := by
  apply h.invalid
  have ne : (selectKey item oid body).tag ≠ 6 := bad
  simp [oidOK,ne]

end Quic.CertExts.Registered
