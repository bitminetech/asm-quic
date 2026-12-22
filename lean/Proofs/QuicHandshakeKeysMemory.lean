import Proofs.QuicHandshakeKeysFrame
namespace Quic.HandshakeKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k child len : Nat} {p : Args} {m t u : Reader}

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
attribute [local irreducible] Quic.MessageHash.hashed Quic.DeriveKeys.reference Quic.ExpandLabel.reference

theorem secretStep (g : Buffers lo n p) (l : Constants p m) (size : len ≤ 7440)
    (h : Started lo n p len m t) (c : Covers lo n b child) (d : Side)
    (post : Quic.DeriveSecret.Post b child (derive p d) len t u) :
    Quic.MessageHash.Matches u p.tls 616 (reference (input p len m)).digest ∧
    collect u (buffer p d) 32 = traffic (input p len m) d ∧ Started lo n p len m u := by
  obtain ⟨hash,answer,frame⟩ := post
  rw [h.args g l size d] at hash answer
  have := slotLoc g d
  have := slotBounds d
  have := (locations g).secret
  refine ⟨hash,asBytes (HandshakeKeys.size _ d) answer,?_,?_⟩
  · rw [← h.secret]
    apply collect_eq
    intro i hi
    have w := inside (secretSpan g).bound hi
    have := (locations g).hash
    apply frame _ (fun x => (secretSpan g).away hi (c _ x))
    · change ¬within (p.tls+616) 32 _
      unfold within at *
      omega
    · change ¬within (buffer p d) 32 _
      unfold within at *
      omega
  · intro a f w
    refine (frame a (fun x => f (c a x)) (fun x => w (.inl x)) ?_).trans (h.frame a f w)
    change ¬within (buffer p d) 32 a
    intro x
    apply w
    right
    unfold within at *
    omega

theorem first (g : Buffers lo n p) (l : Constants p m) (size : len ≤ 7440)
    (h : Started lo n p len m t) (c : Covers lo n b child)
    (post : Quic.DeriveSecret.Post b child (derive p .client) len t u) :
    Secrets lo n p len m u false := by
  obtain ⟨a,b,f⟩ := secretStep g l size h c .client post
  exact ⟨f.secret,a,b,by simp,f.frame⟩

theorem Secrets.second (h : Secrets lo n p len m t false) (g : Buffers lo n p)
    (l : Constants p m) (size : len ≤ 7440) (c : Covers lo n b child)
    (post : Quic.DeriveSecret.Post b child (derive p .server) len t u) :
    Secrets lo n p len m u true := by
  obtain ⟨a,b,f⟩ := secretStep g l size ⟨h.secret,h.frame⟩ c .server post
  refine ⟨f.secret,a,?_,fun _ => b,f.frame⟩
  rw [← h.client]
  apply collect_eq
  intro i hi
  have w := inside (slot g .client).bound hi
  have := (locations g).client
  have := (locations g).hash
  have := (locations g).server
  apply post.frame _ (fun x => (slot g .client).away hi (c _ x))
  · change ¬within (p.tls+616) 32 _
    unfold within at *
    omega
  · change ¬within (buffer p .server) 32 _
    unfold within at *
    omega

theorem hashByte (g : Buffers lo n p) (i : Nat) (hi : i < 32) :
    within (p.tls+616) 32 (Quic.MessageHash.offset p.tls (616+i)) := by
  rw [← Quic.MessageHash.addOffset]
  exact inside (HandshakeKeys.digest g).bound hi

theorem digestKeep (g : Buffers lo n p)
    (h : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest)
    (keep : ∀ a, within (p.tls+616) 32 a → u a = t a) :
    Quic.MessageHash.Matches u p.tls 616 (reference (input p len m)).digest := by
  intro i hi
  have n : (reference (input p len m)).digest.length = 32 :=
    (Quic.DeriveSecret.sizes (request (input p len m) .client)).1
  exact (keep _ (hashByte g i (by omega))).trans (h i hi)

theorem Secrets.args (h : Secrets lo n p len m t true) (g : Buffers lo n p) :
    Quic.InstallKeys.input (pair p) t = install (input p len m) := by
  have r := (h.frame.weaken (g:=writable p) (fun _ w => .inl (.inl w))).role g
  have f : read64 t (p.conn+840) = read64 m (p.conn+840) := by
    apply Quic.InstallKeys.wordSame
    intro i hi
    apply h.frame _ ((flagSpan g).away hi)
    have w := inside (flagSpan g).bound hi
    exact fun x => g.distinct _ (touchIn g x) (component (i:=840) g.conn (by decide) (k:=8) (by decide) _ w)
  change Quic.InstallKeys.Input.mk .handshake (role p t) (collect t (buffer p .client) 32)
    (collect t (buffer p .server) 32) (read64 t (p.conn+840)) = _
  rw [r,h.client,h.server rfl,f];rfl

theorem Secrets.activate (h : Secrets lo n p len m t true) (g : Buffers lo n p)
    (c : Covers lo n b child) (post : Quic.InstallKeys.Post b child (pair p) t u) :
    Active lo n p len m u := by
  obtain ⟨flags,keys,frame⟩ := post
  rw [h.args g,flagAddr] at flags
  rw [h.args g,keyAddr] at keys
  have keep (d : Side) : collect u (buffer p d) 32 = collect t (buffer p d) 32 := by
    apply collect_eq
    intro i hi
    apply frame _ (fun x => (slot g d).away hi (c _ x))
    exact fun w => g.distinct _ (slotIn g d _ (inside (slot g d).bound hi)) (changed g w).1
  refine ⟨?_,digestKeep g h.digest ?_,(keep .client).trans h.client,(keep .server).trans (h.server rfl),flags,keys,?_⟩
  · rw [← h.secret]
    apply collect_eq
    intro i hi
    apply frame _ (fun x => (secretSpan g).away hi (c _ x))
    exact fun w => g.distinct _ (component (i:=88) g.tls (by decide) (k:=32) (by decide) _
      (inside (secretSpan g).bound hi)) (changed g w).1
  · intro a w
    exact frame _ (fun x => (HandshakeKeys.digest g).apart _ w (c _ x))
      (fun y => g.distinct _ (digestIn g _ w) (changed g y).1)
  · intro a f w
    exact (frame _ (fun x => f (c _ x)) (fun x => w (.inr x))).trans
      (h.frame _ f (fun x => w (.inl x)))

end Quic.HandshakeKeys
