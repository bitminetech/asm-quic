import Reference.QuicNextRxKeys
import Proofs.QuicDeriveKeysReference

namespace Quic.NextRxKeys

theorem admitted {x : Input} (h : Valid x) : Quic.ExpandLabel.Admitted (request x) := by
  refine ⟨?_,by change 7 ≤ 32; decide,by change 0 ≤ 32; decide,by change 32 ≤ 64; decide⟩
  change (peer x).length = 32
  unfold peer
  split
  · exact h.2.2.1
  · exact h.2.1

theorem size (x : Input) : (updated x).length = 32 := Quic.ExpandLabel.resultLength _

theorem length {x : Input} (h : Valid x) : (reference x).length = 48 := by
  rw [reference,List.length_append,List.length_take,Quic.DeriveKeys.length,h.2.2.2]
  rfl

theorem retained (x : Input) : (reference x).drop 32 = x.hp := by
  let d := Quic.DeriveKeys.reference (updated x)
  have n : (d.take 32).length = 32 := by rw [List.length_take,Quic.DeriveKeys.length];rfl
  have eq := List.drop_left (l₁:=d.take 32) (l₂:=x.hp)
  rw [n] at eq
  exact eq

#print axioms retained
end Quic.NextRxKeys
