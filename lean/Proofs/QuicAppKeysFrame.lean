import Proofs.QuicAppKeysGeometry
namespace Quic.AppKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k child len : Nat} {p : Args} {m t u : Reader}

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
attribute [local irreducible] Quic.MessageHash.hashed Quic.DeriveKeys.reference Quic.ExpandLabel.reference


theorem Outside.weaken {f g : Addr → Prop} (h : Outside lo n f m t)
    (k : ∀ a, f a → g a) : Outside lo n g m t :=
  fun a x y => h a x (fun w => y (k a w))

theorem Outside.constants (h : Outside lo n (writable p) m t) (g : Buffers lo n p)
    (l : Constants p m) : Constants p t := by
  constructor
  · intro d
    rw [← l.label]
    apply collect_eq
    intro i hi
    have w : within p.labels 24 (atByte (literal p d) i) := by
      unfold literal
      rw [plus]
      exact inside g.labels.bound (by cases d <;> simp [Side.src] <;> omega)
    exact h _ (g.labels.apart _ w) (fun x => (g.separate _ x).1 w)
  · rw [← l.pool]
    apply collect_eq
    intro i hi
    exact h _ (g.pool.away hi) (fun x => (g.separate _ x).2.1 (inside g.pool.bound hi))
  · rw [← l.ku]
    apply collect_eq
    intro i hi
    exact h _ (g.ku.away hi) (fun x => (g.separate _ x).2.2 (inside g.ku.bound hi))

theorem Outside.role (h : Outside lo n (writable p) m t) (g : Buffers lo n p) :
    AppKeys.role p t = AppKeys.role p m := by
  apply Quic.InstallKeys.wordSame
  intro i hi
  apply h _ ((roles g).away hi)
  have w : within (p.conn+16) 8 (atByte (p.conn+16) i) := inside (roles g).bound hi
  rintro (((hash|client|server)|keys)|next)
  · exact g.distinct _ (digestIn g _ hash) (component (i:=16) g.conn (by decide) (k:=8) (by decide) _ w)
  · have := (locations g).role
    have := (locations g).client
    unfold within at *
    omega
  · have := (locations g).role
    have := (locations g).server
    unfold within at *
    omega
  · exact (changed g keys).2.1 w
  · have := (locations g).role
    have := (locations g).next
    unfold within at *
    omega

theorem Outside.tls (h : Outside lo n (writable p) m t) (g : Buffers lo n p)
    (w : within p.tls 8168 a) (clear : ¬within (p.tls+616) 32 a) : t a = m a := by
  apply h _ (g.tls.apart _ w)
  have f := g.distinct _ w
  rintro (((hash|client|server)|keys)|next)
  · exact clear hash
  · exact f (slotIn g .client _ client)
  · exact f (slotIn g .server _ server)
  · exact f (changed g keys).1
  · exact f (component (i:=1896) g.conn (by decide) (k:=48) (by decide) _ next)

theorem Outside.args (h : Outside lo n (writable p) m t) (g : Buffers lo n p)
    (l : Constants p m) (size : len ≤ 7440) (d : Side) :
    Quic.DeriveSecret.inputs (derive p d) len t = request (input p len m) d := by
  have master : collect t (p.tls+184) 32 = collect m (p.tls+184) 32 := by
    apply collect_eq
    intro i hi
    have span : Span lo n (p.tls+184) 32 :=
      slice (i:=184) g.tls (by decide) (by decide) (Nat.le_refl n)
    have loc := pos span.bound hi
    have := (locations g).master
    have := (locations g).hash
    apply h.tls g <;> unfold within <;> omega
  have bytes : collect t (p.tls+728) len = collect m (p.tls+728) len := by
    apply collect_eq
    intro i hi
    have span : Span lo n (p.tls+728) 7440 :=
      slice (i:=728) g.tls (by decide) (by decide) (Nat.le_refl n)
    have loc := pos span.bound (i:=i) (by omega)
    have := (locations g).bytes
    have := (locations g).hash
    apply h.tls g <;> unfold within <;> omega
  change Quic.DeriveSecret.Input.mk (collect t (p.tls+184) 32) (collect t (literal p d) 12)
    (collect t (p.tls+728) len).toByteArray = _
  rw [master,(h.constants g l).label,bytes]
  rfl

theorem secretStep (g : Buffers lo n p) (l : Constants p m) (size : len ≤ 7440)
    (h : Outside lo n (touches p) m t) (c : Covers lo n b child) (d : Side)
    (post : Quic.DeriveSecret.Post b child (derive p d) len t u) :
    Quic.MessageHash.Matches u p.tls 616 (reference (input p len m)).digest ∧
    collect u (buffer p d) 32 = traffic (input p len m) d ∧ Outside lo n (touches p) m u := by
  have args := (h.weaken (g:=writable p) (fun _ w => .inl (.inl w))).args g l size d
  obtain ⟨hash,answer,frame⟩ := post
  rw [args] at hash answer
  refine ⟨hash,?_,?_⟩
  · have length := AppKeys.size (input p len m) d
    apply List.ext_getElem
    · rw [length,collect_size]
    intro i h1 h2
    rw [length] at h2
    have w := answer i h2
    change (traffic (input p len m) d)[i]? = _ at w
    rw [getElem?_pos _ _ (by omega)] at w
    simp only [collect,List.getElem_map,List.getElem_range]
    exact (Option.some.inj w).symm
  · intro a f w
    refine (frame a (fun x => f (c a x)) (fun x => w (.inl x)) ?_).trans (h a f w)
    cases d
    · exact fun x => w (.inr (.inl x))
    · exact fun x => w (.inr (.inr x))

theorem first (g : Buffers lo n p) (l : Constants p m) (size : len ≤ 7440)
    (h : Outside lo n (touches p) m t) (c : Covers lo n b child)
    (post : Quic.DeriveSecret.Post b child (derive p .client) len t u) :
    Secrets lo n p len m u false := by
  obtain ⟨a,b,f⟩ := secretStep g l size h c .client post
  exact ⟨a,b,by simp,f⟩

theorem Secrets.second (h : Secrets lo n p len m t false) (g : Buffers lo n p)
    (l : Constants p m) (size : len ≤ 7440) (c : Covers lo n b child)
    (post : Quic.DeriveSecret.Post b child (derive p .server) len t u) :
    Secrets lo n p len m u true := by
  obtain ⟨a,b,f⟩ := secretStep g l size h.frame c .server post
  refine ⟨a,?_,fun _ => b,f⟩
  rw [← h.client]
  apply collect_eq
  intro i hi
  have w := inside (slot g .client).bound hi
  apply post.frame _ (fun x => (slot g .client).away hi (c _ x))
  · exact fun x => g.distinct _ (digestIn g _ x) (slotIn g .client _ w)
  · change ¬within (buffer p .server) 32 _
    have := (locations g).client
    have := (locations g).server
    unfold within at *
    omega

end Quic.AppKeys
