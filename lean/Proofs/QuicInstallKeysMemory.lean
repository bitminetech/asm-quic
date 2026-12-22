import Expected.QuicInstallKeysMemory
import Proofs.QuicDeriveKeysMemory
import Proofs.QuicInstallKeysReference

namespace Quic.InstallKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice subspan)
open Quic.CrxTouches.Registered (read64)
variable {lo a : Addr} {n child : Nat} {p : Args} {m t u : Reader} {done : List UInt8}

theorem valid (p : Args) (m : Reader) (h : role p m = 0 ∨ role p m = 1) : Valid (input p m) :=
  ⟨h,collect_size _ _ _,collect_size _ _ _⟩

theorem address (p : Args) (h : p.index.toNat < 3) :
    record p = p.conn + p.index * 496 + 344 := by
  have v : p.index = 0 ∨ p.index = 1 ∨ p.index = 2 := by bv_omega
  unfold record space
  rcases v with v|v|v <;> rw [v, BitVec.add_assoc] <;> rfl

theorem wordSame (h : ∀ i < 8, t (atByte a i) = m (atByte a i)) : read64 t a = read64 m a := by
  unfold read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons,List.foldl_nil]
  unfold atByte at h
  rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
    h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide)]

theorem Buffers.out (g : Buffers lo n p) : Span lo n (output p) 96 :=
  slice g.space (by decide) (by decide) (Nat.le_refl _)

theorem Buffers.part (g : Buffers lo n p) (d : Direction) {a : Addr}
    (w : within (atByte (record p) d.start) 48 a) : within (output p) 96 a := by
  have eq := pos g.space.bound (i:=d.start) (by cases d <;> decide)
  unfold output within
  unfold within at w
  rw [pos g.space.bound (by decide)]
  cases d <;> simp [Direction.start] at eq w <;> omega

theorem Buffers.call (g : Buffers lo n p) (le : child ≤ n) (d : Direction) (m : Reader) :
    Quic.DeriveKeys.Buffers lo child (args p m d) := by
  have src : Span lo n (choose (Quic.InstallKeys.role p m) p.client p.server d) 32 := by
    cases d <;> simp only [choose] <;> split <;> first | exact g.client | exact g.server
  refine ⟨⟨src.bound,fun x h => subspan le (src.apart x h)⟩,
    slice g.space (by cases d <;> decide) (by cases d <;> decide) le,
    ⟨g.labels.bound,fun x h => subspan le (g.labels.apart x h)⟩,?_⟩
  intro a ha
  obtain ⟨c,s,l,_⟩ := g.separate a (.inr (g.part d ha))
  refine ⟨?_,l⟩
  cases d <;> simp only [args,choose] <;> split <;> assumption

theorem beginFrame (frame : ∀ a, ¬within lo n a → t a = m a) :
    Progress lo n p m t [] := ⟨rfl,fun a h _ => frame a h⟩

theorem Progress.labels (h : Progress lo n p m t done) (g : Buffers lo n p)
    (len : done.length ≤ 96) (l : collect m p.pool 22 = Quic.DeriveKeys.labels) (d : Direction) :
    Quic.DeriveKeys.LiteralBytes (args p m d) t := by
  refine Eq.trans (collect_eq ?_) l
  intro i hi
  apply h.frame _ (g.labels.away hi)
  exact subspan len (fun w => (g.separate _ (.inr w)).2.2.1 (inside g.labels.bound hi))

theorem Progress.original (h : Progress lo n p m t done) (g : Buffers lo n p)
    (len : done.length ≤ 96) (d : Direction) :
    Quic.DeriveKeys.reference (Quic.DeriveKeys.secret (args p m d) t) = material (input p m) d := by
  have c : collect t p.client 32 = collect m p.client 32 := by
    apply collect_eq
    intro i hi
    exact h.frame _ (g.client.away hi) (subspan len (fun w =>
      (g.separate _ (.inr w)).1 (inside g.client.bound hi)))
  have s : collect t p.server 32 = collect m p.server 32 := by
    apply collect_eq
    intro i hi
    exact h.frame _ (g.server.away hi) (subspan len (fun w =>
      (g.separate _ (.inr w)).2.1 (inside g.server.bound hi)))
  cases d <;> simp only [material,input,Quic.DeriveKeys.secret,args,choose] <;>
    split <;> simp only [c,s]

def next (p : Args) (m : Reader) (done : List UInt8) (d : Direction) :=
  done ++ material (input p m) d

theorem Progress.append (h : Progress lo n p m t done) (g : Buffers lo n p)
    (le : child ≤ n) (d : Direction) (atPos : 272 + done.length = d.start)
    (run : Quic.DeriveKeys.Post lo child (args p m d) t u) :
    Progress lo n p m u (next p m done d) := by
  have bound : d.start ≤ 320 := by cases d <;> decide
  have fit : done.length < 96 := by omega
  unfold Quic.DeriveKeys.Post at run
  rw [h.original g (by omega) d] at run
  have eq : (args p m d).dst = atByte (output p) done.length := by
    rw [output,plus,atPos];rfl
  have addr := pos g.out.bound fit
  obtain ⟨committed,frame⟩ := run
  rw [eq] at committed frame
  unfold next
  constructor
  · rw [List.length_append,collect_split,committed]
    have same : collect u (output p) done.length = collect t (output p) done.length := by
      apply collect_eq
      intro i hi
      have loc := pos g.out.bound (Nat.lt_trans hi fit)
      apply frame _ (subspan le (g.out.away (Nat.lt_trans hi fit)))
      unfold within
      omega
    rw [same,h.committed]
  · intro a stack far
    rw [List.length_append] at far
    refine (frame a (subspan le stack) ?_).trans (h.frame a stack ?_) <;> unfold within at * <;> omega

theorem Progress.flags (h : Progress lo n p m t done) (g : Buffers lo n p) :
    read64 t (record p) = read64 m (record p) := by
  apply wordSame
  intro i hi
  have loc := pos g.space.bound (i:=i) (by omega)
  apply h.frame _ (g.space.away (by omega))
  unfold within output
  rw [pos g.space.bound (by decide)]
  omega

theorem finish (g : Buffers lo n p)
    (h : Progress lo n p m t (reference (input p m)).keys)
    (written : read64 u (record p) = read64 t (record p) ||| 3)
    (outside : ∀ a, ¬within (record p) 8 a → u a = t a) : Post lo n p m u := by
  have len := (extent (input p m)).1
  refine ⟨?_,?_,?_⟩
  · rw [written,h.flags g];rfl
  · have old := h.committed
    rw [len] at old
    refine Eq.trans (collect_eq ?_) old
    intro i hi
    have loc := pos g.out.bound hi
    have start : (output p).toNat = (record p).toNat+272 := pos g.space.bound (by decide)
    apply outside
    unfold within
    omega
  · intro a far free
    refine (outside a (fun w => free (.inl w))).trans (h.frame a far ?_)
    rw [len]
    exact fun w => free (.inr w)

end Quic.InstallKeys
