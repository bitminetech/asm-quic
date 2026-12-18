import Proofs.QuicCertExtsOuter

namespace Quic.CertExts
open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls

/-- The preceding octet determines whether the next octet starts a component. -/
def oidTail (prev : UInt8) : List UInt8 → Bool
  | [] => decide (prev.toNat < 128)
  | b :: rest =>
    if prev.toNat < 128 ∧ b = 128 then false else oidTail b rest

def oidOK (o : Der.Value) : Bool :=
  o.tag == 6 && !(o.content.size == 0) && oidTail 0 o.content.data.toList

private def readByte (atStart : Bool) (b : UInt8) : Except Der.Error Bool := do
  if atStart ∧ b = 128 then throw .value
  return b.toNat < 128

private theorem tail_eq (p : UInt8) (xs : List UInt8) :
    (xs.foldlM readByte (decide (p.toNat < 128))).toOption.getD false = oidTail p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons b rest ih =>
    rw [oidTail,List.foldlM_cons]
    by_cases h : p.toNat < 128 ∧ b = 128
    · simp only [readByte,decide_eq_true_eq,h]
      rfl
    · simp only [readByte,decide_eq_true_eq,h,if_false]
      exact ih b

theorem oid_eq (o : Der.Value) :
    (Der.oid o).toOption = if oidOK o then some o.content else none := by
  unfold Der.oid oidOK
  by_cases tag : o.tag = 6
  · simp only [tag,bne_self_eq_false, Bool.false_eq_true,if_false,beq_self_eq_true,
      Bool.true_and,ByteArray.isEmpty]
    cases e : o.content.size == 0
    · simp only [Bool.not_false,Bool.true_and]
      rw [← tail_eq]
      change (do
        let yes ← o.content.data.toList.foldlM readByte true
        if yes then return o.content else throw Der.Error.value).toOption =
          if (o.content.data.toList.foldlM readByte true).toOption.getD false then
            some o.content else none
      cases o.content.data.toList.foldlM readByte true with
      | error => rfl
      | ok b => cases b <;> rfl
    · rfl
  · have ne : (o.tag == 6) = false := by simpa using tag
    simp only [ne,bne,Bool.not_false,Bool.false_and,Bool.false_eq_true,if_false,if_true]
    rfl

end Quic.CertExts
