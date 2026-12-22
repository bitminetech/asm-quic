import Expected.QuicNextRxKeysMemory
import Proofs.QuicDeriveKeysMemory
import Proofs.QuicNextRxKeysReference

namespace Quic.NextRxKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice subspan)
variable {lo a b : Addr} {n i j child : Nat} {p : Args} {m t u : Reader}

set_option maxHeartbeats 800000

theorem narrow (h : Span lo n a j) (le : ∀ x, within b child x → within lo n x) :
    Span b child a j :=
  ⟨h.bound,fun x w z => h.apart x w (le x z)⟩

theorem Buffers.src (g : Buffers lo n p) : Span lo n (source p m) 32 := by
  unfold source
  split
  · exact slice (i:=1864) g.connection (by decide) (by decide) (Nat.le_refl n)
  · exact slice (i:=1832) g.connection (by decide) (by decide) (Nat.le_refl n)

theorem Buffers.output (g : Buffers lo n p) : Span lo n (dst p) 48 :=
  slice (i:=1896) g.connection (by decide) (by decide) (Nat.le_refl n)

theorem Buffers.old (g : Buffers lo n p) : Span lo n (hp p) 16 :=
  slice (i:=1640) g.connection (by decide) (by decide) (Nat.le_refl n)

theorem Buffers.first (g : Buffers lo n p) (le : ∀ x, within b child x → within lo n x)
    (scratch : Span b child p.tmp 32) : Quic.ExpandLabel.Buffers b child (expand p m) := by
  refine ⟨by change 7 ≤ 32;decide,by change 0 ≤ 32;decide,by change 32 ≤ 64;decide,
    narrow g.src le,narrow g.update le,⟨?_,?_⟩,scratch⟩
  · change 0 + 0 ≤ 2^64
    decide
  · intro x hx
    change within 0 0 x at hx
    simp [within] at hx

theorem Buffers.second (g : Buffers lo n p) (le : child ≤ n)
    (scratch : Span lo child p.tmp 32) : Quic.DeriveKeys.Buffers lo child (derive p) := by
  have sub : ∀ x, within lo child x → within lo n x := by
    unfold within
    intros
    omega
  refine ⟨scratch,narrow g.output sub,narrow g.labels sub,?_⟩
  intro a w
  exact ⟨fun h => g.output.apart a w (g.scratch a h),(g.separate a w).1⟩

theorem params (g : Buffers lo n p) (l : collect m p.ku 7 = label) (same : Outside lo n m t) :
    Quic.ExpandLabel.input (expand p m) t = request (input p m) := by
  have src : collect t (source p m) 32 = peer (input p m) := by
    have eq : collect t (source p m) 32 = collect m (source p m) 32 := by
      apply collect_eq
      intro i hi
      exact same _ ((g.src (m:=m)).away hi)
    rw [eq]
    unfold peer input source
    split <;> rfl
  have ku : collect t p.ku 7 = label := by
    rw [← l]
    apply collect_eq
    intro i hi
    exact same _ (g.update.away hi)
  change Quic.ExpandLabel.Input.mk (collect t (source p m) 32) (collect t p.ku 7) [] 32 = _
  rw [src,ku];rfl

theorem stage (g : Buffers lo n p) (l : collect m p.ku 7 = label) (same : Outside lo n m t)
    (le : ∀ x, within b child x → within lo n x)
    (run : Quic.ExpandLabel.Post b child (expand p m) t u) :
    Staged lo n p m u := by
  constructor
  · apply List.ext_getElem
    · rw [size,collect_size]
    intro i h k
    rw [size] at k
    have ans := run.1 i k
    rw [params g l same] at ans
    change (updated (input p m))[i]? = _ at ans
    rw [getElem?_pos _ _ (by rw [size];exact k)] at ans
    simp only [collect,List.getElem_map,List.getElem_range]
    exact (Option.some.inj ans).symm
  · intro a far
    exact (run.2 a (fun h => far (le a h)) (fun h => far (g.scratch a h))).trans (same a far)

theorem Staged.keys (h : Staged lo n p m t) (le : child ≤ n)
    (run : Quic.DeriveKeys.Post lo child (derive p) t u) :
    Derived lo n p m u := by
  have eq : Quic.DeriveKeys.secret (derive p) t = updated (input p m) := h.secret
  obtain ⟨committed,frame⟩ := run
  rw [eq,Quic.DeriveKeys.length] at committed frame
  exact ⟨committed,fun a far off => (frame a (subspan le far) off).trans (h.frame a far)⟩

theorem Derived.retained (h : Derived lo n p m t) (g : Buffers lo n p) :
    collect t (hp p) 16 = (input p m).hp := by
  apply collect_eq
  intro i hi
  apply h.frame _ (g.old.away hi)
  have first : (hp p).toNat = p.conn.toNat+1640 := pos g.connection.bound (i:=1640) (by decide)
  have last : (dst p).toNat = p.conn.toNat+1896 := pos g.connection.bound (i:=1896) (by decide)
  have loc := pos g.old.bound hi
  unfold within
  omega

theorem finish (g : Buffers lo n p) (h : Derived lo n p m t)
    (put : collect u (atByte (dst p) 32) 16 = collect t (hp p) 16)
    (keep : ∀ a, ¬within (atByte (dst p) 32) 16 a → u a = t a) :
    Post lo n p m u := by
  have loc := pos g.output.bound (i:=32) (by decide)
  constructor
  · have initial : collect u (dst p) 32 = collect t (dst p) 32 := by
      apply collect_eq
      intro i hi
      have eq := pos g.output.bound (i:=i) (by omega)
      apply keep
      unfold within
      omega
    rw [show 48 = 32+16 by decide,collect_split,put,h.retained g,initial,reference,← h.keys,
      show 48 = 32+16 by decide,collect_split]
    rw [List.take_left' (collect_size t (dst p) 32)]
  · intro a far off
    exact (keep a (by unfold within at *;omega)).trans (h.frame a far off)

#print axioms finish
end Quic.NextRxKeys
