import Proofs.QuicAppKeysFrame
namespace Quic.AppKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k child len : Nat} {p : Args} {m t u : Reader}

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
attribute [local irreducible] Quic.MessageHash.hashed Quic.DeriveKeys.reference Quic.ExpandLabel.reference

theorem hashByte (g : Buffers lo n p) (i : Nat) (hi : i < 32) :
    within (p.tls+616) 32 (Quic.MessageHash.offset p.tls (616+i)) := by
  rw [← Quic.MessageHash.addOffset]
  exact inside (AppKeys.digest g).bound hi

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
  have f : read64 t (p.conn+1336) = read64 m (p.conn+1336) := by
    apply Quic.InstallKeys.wordSame
    intro i hi
    apply h.frame _ ((flagSpan g).away hi)
    have w := inside (flagSpan g).bound hi
    rintro (hash|left|right)
    · exact g.distinct _ (digestIn g _ hash) (component (i:=1336) g.conn (by decide) (k:=8) (by decide) _ w)
    · have := (locations g).flag
      have := (locations g).client
      unfold within at *
      omega
    · have := (locations g).flag
      have := (locations g).server
      unfold within at *
      omega
  change Quic.InstallKeys.Input.mk .applicationData (role p t) (collect t (buffer p .client) 32)
    (collect t (buffer p .server) 32) (read64 t (p.conn+1336)) = _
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
    intro w
    obtain ⟨_,_,client,server,_⟩ := changed g w
    have loc := inside (slot g d).bound hi
    cases d
    · exact client loc
    · exact server loc
  refine ⟨digestKeep g h.digest ?_,(keep .client).trans h.client,(keep .server).trans (h.server rfl),flags,keys,?_⟩
  · intro a w
    exact frame _ (fun x => (AppKeys.digest g).apart _ w (c _ x))
      (fun y => g.distinct _ (digestIn g _ w) (changed g y).1)
  · intro a f w
    exact (frame _ (fun x => f (c _ x)) (fun x => w (.inr x))).trans
      (h.frame _ f (fun x => w (.inl x)))

theorem Active.args (h : Active lo n p len m t) (g : Buffers lo n p) :
    Quic.NextRxKeys.input (updateArgs p) t = upcoming (input p len m) := by
  have r := (h.frame.weaken (g:=writable p) (fun _ w => .inl w)).role g
  have hp : collect t (p.conn+1640) 16 = ((reference (input p len m)).keys.drop 32).take 16 := by
    rw [← h.keys,show 96 = 32+64 by decide,collect_split,List.drop_left' (collect_size _ _ _),
      collect_split _ _ 16 48,List.take_left' (collect_size _ _ _)]
    rw [atByte,BitVec.add_assoc];rfl
  change Quic.NextRxKeys.Input.mk (role p t) (collect t (buffer p .client) 32)
    (collect t (buffer p .server) 32) (collect t (p.conn+1640) 16) = _
  rw [r,h.client,h.server,hp];rfl

theorem Active.finish (h : Active lo n p len m t) (g : Buffers lo n p)
    (c : Covers lo n b child) (post : Quic.NextRxKeys.Post b child (updateArgs p) t u) :
    Post lo n p len m u := by
  obtain ⟨keys,frame⟩ := post
  rw [h.args g] at keys
  have keep (a : Addr) (away : ¬within lo n a) (w : ¬within (p.conn+1896) 48 a) : u a = t a :=
    frame _ (fun x => away (c _ x)) w
  have stable {a : Addr} {k : Nat} (s : Span lo n a k)
      (ends : a.toNat + k ≤ p.conn.toNat+1896) : collect u a k = collect t a k := by
    apply collect_eq
    intro i hi
    apply keep _ (s.away hi)
    have := pos s.bound hi
    have := (locations g).next
    unfold within;omega
  obtain ⟨_,flag,key,left,right,last,_,_,_⟩ := locations g
  refine ⟨digestKeep g h.digest ?_,(stable (slot g .client) (by omega)).trans h.client,
    (stable (slot g .server) (by omega)).trans h.server,?_,
    (stable (keySpan g) (by omega)).trans h.keys,keys,?_⟩
  · intro x w
    exact keep x ((AppKeys.digest g).apart _ w) (fun y => g.distinct _ (digestIn g _ w)
      (component (i:=1896) g.conn (by decide) (k:=48) (by decide) _ y))
  · rw [← h.flags]
    apply Quic.InstallKeys.wordSame
    intro i hi
    apply keep _ ((flagSpan g).away hi)
    have := pos (flagSpan g).bound hi
    unfold within;omega
  · intro a f w
    exact (keep _ f (fun x => w (.inr x))).trans (h.frame _ f (fun x => w (.inl x)))

#print axioms Active.finish
end Quic.AppKeys
