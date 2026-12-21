import Proofs.QuicFrameAckFields

namespace Quic.FrameAck

structure Triple (wire rest : Wire) (x y z : Nat) : Prop where
  small : wire.length ≤ rest.length + 24
  progress : rest.length + 3 ≤ wire.length
  suffix : rest = wire.drop (wire.length - rest.length)
  first : x < 2^62
  second : y < 2^62
  third : z < 2^62

theorem decode_field {wire rest : Wire} {v : Nat} (h : decode wire = some (v,rest)) :
    Field wire rest (wire.length - rest.length) v := by
  unfold decode at h
  split at h
  · contradiction
  · rename_i n a xs ha
    cases h
    have f := field ha
    have := f.size
    rwa [show wire.length - rest.length = n by omega]

theorem triple_fields {wire rest : Wire} {x y z : Nat}
    (h : triple wire = some (x,y,z,rest)) : Triple wire rest x y z := by
  unfold triple at h
  cases ha : decode wire with
  | none => simp [ha] at h
  | some a =>
    obtain ⟨u,xs⟩ := a
    cases hb : decode xs with
    | none => simp [ha,hb] at h
    | some b =>
      obtain ⟨v,ys⟩ := b
      cases hc : decode ys with
      | none => simp [ha,hb,hc] at h
      | some c =>
        obtain ⟨w,zs⟩ := c
        simp [ha,hb,hc] at h
        obtain ⟨rfl,rfl,rfl,rfl⟩ := h
        obtain ⟨hp,hq,hr,hs,ht⟩ := decode_field ha
        obtain ⟨ip,iq,ir,isuf,it⟩ := decode_field hb
        obtain ⟨jp,jq,jr,js,jt⟩ := decode_field hc
        refine ⟨by omega,by omega,?_,ht,it,jt⟩
        calc
          zs = ys.drop (ys.length - zs.length) := js
          _ = (xs.drop (xs.length - ys.length)).drop (ys.length - zs.length) :=
            congrArg (fun l : Wire => l.drop (ys.length - zs.length)) isuf
          _ = wire.drop (wire.length - zs.length) := by
            rw [List.drop_drop]
            exact (congrArg (fun l : Wire => l.drop ((xs.length - ys.length) +
              (ys.length - zs.length))) hs).trans (by rw [List.drop_drop]; congr 1; omega)

theorem ecn_triple (wire : Wire) : decodeECN wire = (triple wire).map (·.2.2.2) := by
  unfold decodeECN triple
  cases decode wire with
  | none => rfl
  | some a =>
    obtain ⟨_,xs⟩ := a
    simp only [bind,Option.bind]
    cases decode xs with
    | none => rfl
    | some b =>
      obtain ⟨_,ys⟩ := b
      simp only [Option.bind]
      cases decode ys <;> rfl

/-- The working list is in reverse publication order. Every older range
    ends at least two packet numbers below its predecessor's lower edge. -/
inductive Ordered (nextPN : Nat) : Nat → List Range → Prop
  | first {lo hi} (bounds : lo ≤ hi) (sent : hi < nextPN) (fits : hi < 2^62) :
      Ordered nextPN lo [⟨lo,hi⟩]
  | more {lo hi prev rs} (bounds : lo ≤ hi) (gap : hi + 2 ≤ prev)
      (earlier : Ordered nextPN prev rs) : Ordered nextPN lo (⟨lo,hi⟩::rs)

theorem Ordered.top {n lo rs} (h : Ordered n lo rs) :
    lo < n ∧ lo < 2^62 ∧ 0 < rs.length := by
  induction h <;> simp only [List.length_cons] <;> omega

/-- Enough bytes must have been consumed before the next range is published.
    The count field itself may be arbitrarily large within the varint domain. -/
structure Prefix (size nextPN prior : Nat) (rs : List Range) (wire : Wire) : Prop where
  cap : size ≤ 1504
  used : 2 * rs.length + 2 + wire.length ≤ size
  order : Ordered nextPN prior rs

namespace Prefix
variable {size nextPN prior : Nat} {rs : List Range} {wire rest : Wire}
    {gap len n : Nat} (h : Prefix size nextPN prior rs wire)
include h

theorem room : rs.length < Expected.capacity := by
  change rs.length < 763
  have := h.used
  have := h.cap
  omega

theorem extend (v : Pair wire rest n gap len) (enough : gap + 2 + len ≤ prior) :
    let hi := prior - (gap + 2)
    let lo := hi - len
    Prefix size nextPN lo (⟨lo,hi⟩ :: rs) rest := by
  dsimp only
  refine ⟨h.cap,?_,.more (Nat.sub_le _ _) (by omega) h.order⟩
  rw [List.length_cons]
  have := v.size
  have := v.positive
  have := h.used
  omega

end Prefix
end Quic.FrameAck
