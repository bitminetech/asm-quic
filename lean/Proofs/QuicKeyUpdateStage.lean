import Proofs.QuicKeyUpdateEffects

namespace Quic.KeyUpdate
open Quic.HkdfExtract (Addr within atByte inside)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k l child : Nat} {p : Args} {m t u v : Reader}

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] Quic.ExpandLabel.reference Quic.DeriveKeys.reference

theorem Buffers.slotSpan (g : Buffers lo n p) (d : Side) : Span lo n (slot p d) 32 :=
  g.span (i:=d.slot) (by cases d <;> decide) (by decide)

theorem Buffers.forExpand (g : Buffers lo n p) (c : Covers lo n b child) (d : Side)
    (scratch : Span b child p.tmp 32) : Quic.ExpandLabel.Buffers b child (expand p d) := by
  refine ⟨by change 7 ≤ 32;decide,by change 0 ≤ 32;decide,by change 32 ≤ 64;decide,
    Quic.NextRxKeys.narrow (g.slotSpan d) c,Quic.NextRxKeys.narrow g.update c,⟨?_,?_⟩,scratch⟩
  · change 0 + 0 ≤ 2^64
    decide
  · intro x hx
    change within 0 0 x at hx
    simp [within] at hx

theorem Buffers.forDerive (g : Buffers lo n p) (c : Covers lo n b child) (m : Reader) :
    Quic.DeriveKeys.Buffers b child (derive p m) := by
  refine ⟨?_,Quic.NextRxKeys.narrow (g.span (i:=1656) (k:=48) (by decide) (by decide)) c,
    Quic.NextRxKeys.narrow g.labels c,?_⟩
  · change Span b child (ownSlot p m) 32
    unfold ownSlot
    split <;> exact Quic.NextRxKeys.narrow (g.slotSpan _) c
  intro x w
  change within (field p 1656) 48 x at w
  refine ⟨?_,(g.separate _ (g.allow (by decide) (by decide) w)).2⟩
  change ¬within (ownSlot p m) 32 x
  have := g.loc (i:=1656) (by decide)
  have := g.loc (i:=1832) (by decide)
  have := g.loc (i:=1864) (by decide)
  unfold ownSlot
  split
  · change ¬within (field p 1832) 32 x
    unfold within at *
    omega
  · change ¬within (field p 1864) 32 x
    unfold within at *
    omega

theorem Buffers.forNext (g : Buffers lo n p) (c : Covers lo n b child)
    (scratch : Covers b child p.nextTmp 32) : Quic.NextRxKeys.Buffers b child (nextArgs p) := by
  refine ⟨?_,Quic.NextRxKeys.narrow g.update c,Quic.NextRxKeys.narrow g.labels c,scratch,?_⟩
  · change Span b child p.conn 1944
    simpa [field,atByte] using Quic.NextRxKeys.narrow (g.span (i:=0) (k:=1944) (by decide) (by decide)) c
  intro a w
  have z := g.separate a (g.allow (i:=1896) (k:=48) (by decide) (by decide) w)
  exact ⟨z.2,z.1⟩

theorem staged (g : Buffers lo n p) (c : Covers lo n b child) (d : Side)
    (l : Constants p m) (run : Quic.ExpandLabel.Post b child (expand p d) m t) :
    collect t p.tmp 32 = updated (input p m) d ∧ Outside lo n m t := by
  have params : Quic.ExpandLabel.input (expand p d) m = request (input p m) d := by
    change Quic.ExpandLabel.Input.mk (collect m (slot p d) 32) (collect m p.ku 7) [] 32 = _
    rw [l.update]
    cases d <;> rfl
  constructor
  · apply List.ext_getElem
    · rw [size,collect_size]
    intro i h k
    rw [size] at k
    have ans := run.1 i k
    rw [params] at ans
    change (updated (input p m) d)[i]? = _ at ans
    rw [getElem?_pos _ _ (by rw [size];exact k)] at ans
    simp only [collect,List.getElem_map,List.getElem_range]
    exact (Option.some.inj ans).symm
  · intro a far
    exact run.2 a (fun h => far (c a h)) (fun h => far (g.scratch a h))

theorem updatedEq (d : Side) (eq : collect t (slot p d) 32 = collect m (slot p d) 32) :
    updated (input p t) d = updated (input p m) d := by
  have e : secret (input p t) d = secret (input p m) d := by cases d <;> exact eq
  unfold updated request
  rw [e]

theorem rotate (g : Buffers lo n p) (c : Covers lo n b child) (d : Side)
    (l : Constants p m) (run : Quic.ExpandLabel.Post b child (expand p d) m t)
    (copy : Copied lo n p p.tmp d.slot 32 t u) :
    read p d.slot 32 u = updated (input p m) d ∧ Change lo n p d.slot 32 m u := by
  obtain ⟨data,f⟩ := staged g c d l run
  exact ⟨copy.data.trans data,copy.frame.before f⟩

#print axioms rotate
end Quic.KeyUpdate
