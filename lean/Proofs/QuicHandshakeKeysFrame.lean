import Proofs.QuicHandshakeKeysGeometry
namespace Quic.HandshakeKeys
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
    have w : within p.labels 183 (atByte (literal p d) i) := by
      unfold literal
      rw [plus]
      exact inside g.labels.bound (by cases d <;> simp [Side.src] <;> omega)
    exact h _ (g.labels.apart _ w) (fun x => (g.separate _ x).1 w)
  · rw [← l.pool]
    apply collect_eq
    intro i hi
    exact h _ (g.pool.away hi) (fun x => (g.separate _ x).2 (inside g.pool.bound hi))
  · rw [← l.saltBytes]
    apply collect_eq
    intro i hi
    have w : within p.labels 183 (atByte p.labels i) := by
      exact inside g.labels.bound (by omega)
    exact h _ (g.labels.apart _ w) (fun x => (g.separate _ x).1 w)
  · rw [← l.hashBytes]
    apply collect_eq
    intro i hi
    have w : within p.labels 183 (atByte (p.labels+32) i) := by
      change within p.labels 183 (atByte (atByte p.labels 32) i)
      rw [plus]
      exact inside g.labels.bound (by omega)
    exact h _ (g.labels.apart _ w) (fun x => (g.separate _ x).1 w)
  · rw [← l.derived]
    apply collect_eq
    intro i hi
    have w : within p.labels 183 (atByte (p.labels+176) i) := by
      change within p.labels 183 (atByte (atByte p.labels 176) i)
      rw [plus]
      exact inside g.labels.bound (by omega)
    exact h _ (g.labels.apart _ w) (fun x => (g.separate _ x).1 w)

theorem Outside.role (h : Outside lo n (writable p) m t) (g : Buffers lo n p) :
    HandshakeKeys.role p t = HandshakeKeys.role p m := by
  apply Quic.InstallKeys.wordSame
  intro i hi
  apply h _ ((roles g).away hi)
  have w := inside (roles g).bound hi
  have z := component (i:=16) g.conn (by decide) (k:=8) (by decide) _ w
  rintro ((x|keys)|last)
  · exact g.distinct _ (touchIn g x) z
  · exact (changed g keys).2 w
  · exact g.distinct _ (component (i:=184) g.tls (by decide) (k:=32) (by decide) _ last) z

theorem Outside.tls (h : Outside lo n (writable p) m t) (g : Buffers lo n p)
    (w : within p.tls 8168 a) (clear : p.tls.toNat + 648 ≤ a.toNat) : t a = m a := by
  apply h _ (g.tls.apart _ w)
  have := (locations g).secret
  have := (locations g).master
  have := (locations g).hash
  rintro ((x|keys)|last)
  · unfold touches within at x
    omega
  · exact g.distinct _ w (changed g keys).1
  · unfold within at last
    omega

theorem asBytes {v : List UInt8} (l : v.length = 32)
    (a : ∀ i < 32, v[i]? = some (UInt8.ofBitVec (t (atByte b i)))) :
    collect t b 32 = v := by
  apply List.ext_getElem
  · rw [l,collect_size]
  intro i h1 h2
  have w := a i (by omega)
  rw [getElem?_pos _ _ (by omega)] at w
  simp only [collect,List.getElem_map,List.getElem_range]
  exact (Option.some.inj w).symm

theorem extractBytes {q : Quic.HkdfExtract.Inputs} (h : Quic.HkdfExtract.Answer q t u) :
    collect u q.dst 32 =
      Quic.HkdfExtract.reference (Quic.HkdfExtract.input t q.salt) (Quic.HkdfExtract.input t q.ikm) :=
  asBytes (Quic.HkdfExtract.result_length _ _) (fun i hi => h ⟨i,hi⟩)

theorem readSome (m : Reader) (ha : a ≠ 0) :
    Quic.HkdfExtract.input m a = some (collect m a 32) := by
  rw [Quic.HkdfExtract.input,if_neg ha];rfl

structure Started (lo : Addr) (n : Nat) (p : Args) (len : Nat) (m t : Reader) : Prop where
  secret : collect t (p.tls+88) 32 = handshake (input p len m)
  frame : Outside lo n (touches p) m t

theorem start (g : Buffers lo n p) (l : Constants p m)
    (h : ∀ a, ¬within lo n a → t a = m a) (c : Covers lo n b child)
    (post : Quic.HkdfExtract.Post b child (initial p) t u) :
    Started lo n p len m u := by
  have z : (p.tls+56).toNat = p.tls.toNat+56 := pos g.tls.bound (i:=56) (by decide)
  have nz : p.tls+56 ≠ 0 := by intro q; rw [q] at z; simp at z
  have shared : Span lo n (p.tls+56) 32 := slice (i:=56) g.tls (by decide) (by decide) (Nat.le_refl n)
  have sh : collect t (p.tls+56) 32 = collect m (p.tls+56) 32 :=
    collect_eq (fun _ hi => h _ (shared.away hi))
  have ls : collect t p.labels 32 = salt := by
    rw [← l.saltBytes]
    apply collect_eq
    exact fun i hi => h _ (g.labels.away (by omega))
  constructor
  · have eq := extractBytes post.1
    unfold initial at eq
    dsimp only at eq
    rw [readSome t g.nonzero,readSome t nz,ls,sh] at eq
    exact eq
  · intro a f w
    refine (post.2 _ (fun x => f (c _ x)) ?_).trans (h _ f)
    change ¬within (p.tls+88) 32 a
    intro x
    apply w
    right
    unfold within at *
    omega

theorem Started.args (h : Started lo n p len m t) (g : Buffers lo n p)
    (l : Constants p m) (size : len ≤ 7440) (d : Side) :
    Quic.DeriveSecret.inputs (derive p d) len t = request (input p len m) d := by
  have f := h.frame.weaken (g:=writable p) (fun _ w => .inl (.inl w))
  have bytes : collect t (p.tls+728) len = collect m (p.tls+728) len := by
    apply collect_eq
    intro i hi
    have span : Span lo n (p.tls+728) 7440 :=
      slice (i:=728) g.tls (by decide) (by decide) (Nat.le_refl n)
    have loc := pos span.bound (i:=i) (by omega)
    have := (locations g).bytes
    have := (locations g).hash
    apply f.tls g
    · unfold within; omega
    · omega
  change Quic.DeriveSecret.Input.mk (collect t (p.tls+88) 32) (collect t (literal p d) 12)
    (collect t (p.tls+728) len).toByteArray = _
  rw [h.secret,(f.constants g l).label,bytes]
  rfl

end Quic.HandshakeKeys
