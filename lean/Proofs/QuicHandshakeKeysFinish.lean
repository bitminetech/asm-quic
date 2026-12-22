import Proofs.QuicHandshakeKeysMemory
namespace Quic.HandshakeKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice)
open Quic.CrxTouches.Registered (read64)
variable {lo a b : Addr} {n i j k child len : Nat} {p : Args} {m t u : Reader}

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
attribute [local irreducible] traffic Quic.MessageHash.hashed Quic.DeriveKeys.reference Quic.ExpandLabel.reference


structure Preserved (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) : Prop where
  secret : collect t (p.tls+88) 32 = (reference (input p len m)).secret
  digest : Quic.MessageHash.Matches t p.tls 616 (reference (input p len m)).digest
  client : collect t (buffer p .client) 32 = (reference (input p len m)).client
  server : collect t (buffer p .server) 32 = (reference (input p len m)).server
  flags : read64 t (p.conn+840) = (reference (input p len m)).flags
  keys : collect t (p.conn+1112) 96 = (reference (input p len m)).keys
  frame : Outside lo n (writable p) m t

theorem Preserved.step (h : Preserved lo n p len m t) (g : Buffers lo n p)
    (c : Covers lo n b child) (k : Outside b child (within (p.tls+184) 32) t u) :
    Preserved lo n p len m u := by
  have keep (a : Addr) (w : touches p a) : u a = t a := by
    apply k _ (fun x => g.tls.apart _ (touchIn g w) (c _ x))
    have := (locations g).secret
    have := (locations g).master
    have := (locations g).hash
    unfold touches within at w
    unfold within
    omega
  have slotEq (d : Side) : collect u (buffer p d) 32 = collect t (buffer p d) 32 := by
    apply collect_eq
    intro i hi
    apply keep
    right
    have := inside (slot g d).bound hi
    have := (locations g).secret
    have := slotLoc g d
    have := slotBounds d
    unfold within at *
    omega
  have conn (a : Addr) (w : within p.conn 1336 a) : u a = t a :=
    k _ (fun x => g.conn.apart _ w (c _ x))
      (fun x => g.distinct _ (component (i:=184) g.tls (by decide) (k:=32) (by decide) _ x) w)
  refine ⟨?_,digestKeep g h.digest (fun a w => keep a (.inl w)),(slotEq .client).trans h.client,
    (slotEq .server).trans h.server,?_,?_,?_⟩
  · rw [← h.secret]
    apply collect_eq
    intro i hi
    apply keep
    right
    have := inside (secretSpan g).bound hi
    unfold within at *
    omega
  · rw [← h.flags]
    apply Quic.InstallKeys.wordSame
    intro i hi
    exact conn _ (component (i:=840) g.conn (by decide) (k:=8) (by decide) _ (inside (flagSpan g).bound hi))
  · rw [← h.keys]
    apply collect_eq
    intro i hi
    exact conn _ (component (i:=1112) g.conn (by decide) (k:=96) (by decide) _ (inside (keySpan g).bound hi))
  · intro a f w
    exact (k _ (fun x => f (c _ x)) (fun x => w (.inr x))).trans (h.frame _ f w)

structure Expanded (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader)
    : Prop extends Preserved lo n p len m t where
  salt : collect t (p.tls+184) 32 = seed (input p len m)

theorem Active.expand (h : Active lo n p len m t) (g : Buffers lo n p)
    (l : Constants p m) (c : Covers lo n b child)
    (post : Quic.ExpandLabel.Post b child (expandArgs p) t u) :
    Expanded lo n p len m u := by
  have f := h.frame.weaken (g:=writable p) (fun _ w => .inl w)
  have keep : Preserved lo n p len m t := ⟨h.secret,h.digest,h.client,h.server,h.flags,h.keys,f⟩
  have labels := f.constants g l
  have args : Quic.ExpandLabel.input (expandArgs p) t = expansion (input p len m) := by
    change Quic.ExpandLabel.Input.mk (collect t (p.tls+88) 32) (collect t (p.labels+176) 7)
      (collect t (p.labels+32) 32) 32 = _
    rw [h.secret,labels.derived,labels.hashBytes]
    rfl
  refine ⟨keep.step g c post.2,asBytes (seedLength _) ?_⟩
  intro i hi
  have ans := post.1 i hi
  rw [args] at ans
  exact ans

theorem Expanded.finish (h : Expanded lo n p len m t) (g : Buffers lo n p)
    (c : Covers lo n b child) (post : Quic.HkdfExtract.Post b child (finalArgs p) t u) :
    Post lo n p len m u := by
  have keep := h.toPreserved.step g c post.2
  refine ⟨keep.secret,keep.digest,keep.client,keep.server,keep.flags,keep.keys,?_,keep.frame⟩
  have nz : p.tls+184 ≠ 0 := by
    have z := (locations g).master
    intro q
    rw [q] at z
    simp at z
  have eq := extractBytes post.1
  unfold finalArgs at eq
  dsimp only at eq
  rw [readSome t nz,h.salt] at eq
  exact eq

#print axioms Expanded.finish
end Quic.HandshakeKeys
