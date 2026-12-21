import Proofs.QuicV2Reference
import Proofs.QuicFrameAck
import Reference.QuicV3

namespace Quic.FrameAck

abbrev Wire := List UInt8

structure Field (wire rest : Wire) (width value : Nat) : Prop where
  positive : 1 ≤ width
  small : width ≤ 8
  size : width + rest.length = wire.length
  suffix : rest = wire.drop width
  fits : value < 2^62

theorem field {wire rest : Wire} {n v : Nat}
    (h : Vget.reference wire = .ok (n,v,rest)) : Field wire rest n v := by
  obtain ⟨pos,le,small,tail⟩ := V2.first_width _ _ _ _ h
  refine ⟨pos,small,by rw [tail,List.length_drop]; omega,tail,?_⟩
  unfold Vget.reference at h
  split at h
  · contradiction
  · rename_i x xs _
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2.1 ▸ x.isLt

structure Pair (wire rest : Wire) (n gap len : Nat) : Prop where
  positive : 2 ≤ n
  small : n ≤ 16
  size : n + rest.length = wire.length
  suffix : rest = wire.drop n
  gapFits : gap < 2^62
  lenFits : len < 2^62
  staged : V2.atFrameCursor wire = .ok (n,gap,len)

theorem pair {wire rest : Wire} {n gap len : Nat}
    (h : V2.reference wire = .ok (n,gap,len,rest)) : Pair wire rest n gap len := by
  have staged : V2.atFrameCursor wire = .ok (n,gap,len) := by
    rw [V2.frame_eq_reference,V2.result,h]; rfl
  unfold V2.reference at h
  cases ha : Vget.reference wire with
  | error _ => simp [ha, bind, Except.bind] at h
  | ok a =>
    obtain ⟨j,x,xs⟩ := a
    cases hb : Vget.reference xs with
    | error _ => simp [ha,hb,bind,Except.bind] at h
    | ok b =>
      obtain ⟨k,y,ys⟩ := b
      simp [ha,hb,bind,Except.bind,pure,Except.pure] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      obtain ⟨p,q,r,s,t⟩ := field ha
      obtain ⟨p',q',r',s',t'⟩ := field hb
      exact ⟨by omega,by omega,by omega,by rw [s',s,List.drop_drop],t,t',staged⟩

def triple (wire : Wire) : Option (Nat × Nat × Nat × Wire) := do
  let (x,xs) ← decode wire
  let (y,ys) ← decode xs
  let (z,zs) ← decode ys
  pure (x,y,z,zs)

theorem triple_v3 (i : Nat) (wire : Wire) :
    V3.reference i wire =
      match triple wire with
      | none => .error 2
      | some (a,b,c,rest) => .ok ([BitVec.ofNat 64 a, BitVec.ofNat 64 b,
          BitVec.ofNat 64 c],i + (wire.length - rest.length)) := by
  have code : ∀ (w : Wire) (e : UInt64), Vget.reference w = .error e → e = 2 := by
    intro w e h
    unfold Vget.reference at h
    split at h <;> simp_all
  unfold V3.reference triple decode
  rw [V3.read]
  cases ha : Vget.reference wire with
  | error e => rw [code _ _ ha]; rfl
  | ok a =>
    obtain ⟨j,x,xs⟩ := a
    simp only [bind,Except.bind,Option.bind]
    rw [V3.read]
    cases hb : Vget.reference xs with
    | error e => rw [code _ _ hb]; rfl
    | ok b =>
      obtain ⟨k,y,ys⟩ := b
      simp only [bind,Except.bind]
      rw [V3.read]
      cases hc : Vget.reference ys with
      | error e => rw [code _ _ hc]; rfl
      | ok c =>
        obtain ⟨l,z,zs⟩ := c
        have sizes := (field ha).size
        have more := (field hb).size
        have last := (field hc).size
        simp only [bind,Except.bind,pure,Except.pure,V3.read]
        rw [show i + j + k + l = i + (wire.length - zs.length) by omega]

end Quic.FrameAck
