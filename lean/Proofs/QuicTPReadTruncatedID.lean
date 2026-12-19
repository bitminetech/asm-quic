import Proofs.QuicTPReadPublic

namespace Quic.TPRead
open EthLib.Networking.Quic (Varint)

def TruncatedID (wire : Wire) : Prop :=
  wire ≠ [] ∧ (Varint.decodeList wire).toOption = none

theorem TruncatedID.transfer {c d : Context} {x y : Wire}
    (bad : TruncatedID x) (pub : PublicWire c d x y) : TruncatedID y := by
  have same := congrArg (fun z => z.2.2) pub.frame
  constructor
  · rw [ne_eq,← List.length_eq_zero_iff,← pub.size,List.length_eq_zero_iff]
    exact bad.1
  · cases next : (Varint.decodeList y).toOption with
    | none => rfl
    | some value => simp [framing,bad.2,next] at same

theorem truncatedPair (c d : Context) :
    PublicWire c d [0x80,0] [0x81,1] ∧
    TruncatedID [0x80,0] ∧ TruncatedID [0x81,1] := by
  exact ⟨.stop rfl rfl rfl,⟨by decide,rfl⟩,⟨by decide,rfl⟩⟩

end Quic.TPRead
