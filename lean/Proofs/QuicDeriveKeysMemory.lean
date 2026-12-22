import Expected.QuicDeriveKeysMemory
import Proofs.QuicDeriveKeysReference
import Proofs.QuicExpandLabelEncoding

namespace Quic.DeriveKeys
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_size collect_split collect_eq)
variable {lo a b : Addr} {n i j child : Nat} {p : Args} {m t u : Reader}
  {done : List UInt8}

theorem subspan (h : j ≤ n) (w : ¬within lo n a) : ¬within lo j a :=
  fun x => w ⟨x.1,Nat.lt_of_lt_of_le x.2 (Nat.add_le_add_left h _)⟩

theorem pos (fit : a.toNat + n ≤ 2^64) (hi : i < n) :
    (atByte a i).toNat = a.toNat + i := by
  rw [atByte,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem slice (s : Span lo n a j) (fit : i < j) {k : Nat} (endAt : i+k ≤ j)
    (le : child ≤ n) : Span lo child (atByte a i) k := by
  have eq := pos s.bound fit
  have := s.bound
  refine ⟨by omega,?_⟩
  intro x hx
  apply subspan le
  apply s.apart
  unfold within at *
  omega

theorem Buffers.narrow (h : Buffers lo n p) (le : child ≤ n) (k : Part) :
    Quic.ExpandLabel.Buffers lo child (args p k) := by
  unfold args
  refine ⟨?_,?_,?_,⟨h.secret.bound,fun x hx => subspan le (h.secret.apart x hx)⟩,
    ?_,⟨?_,?_⟩,?_⟩
  · change (BitVec.ofNat 64 k.label.length).toNat ≤ 32
    cases k <;> decide
  · change (0 : Addr).toNat ≤ 32
    decide
  · change (BitVec.ofNat 64 k.length).toNat ≤ 64
    cases k <;> decide
  · apply slice (k:=(BitVec.ofNat 64 k.label.length).toNat) h.literals _ _ le <;> cases k <;> decide
  · change (0 : Addr).toNat + (0 : Addr).toNat ≤ 2^64
    decide
  · intro x hx
    change within 0 0 x at hx
    simp [within] at hx
  · apply slice (k:=(BitVec.ofNat 64 k.length).toNat) h.output _ _ le <;> cases k <;> decide

theorem literals (h : LiteralBytes p m) (k : Part) :
    collect m (atByte p.pool k.literal) k.label.length = k.label := by
  have split : k.literal + (k.label.length + (22 - (k.literal+k.label.length))) = 22 := by
    cases k <;> decide
  unfold LiteralBytes at h
  rw [← split,collect_split,collect_split m (atByte p.pool k.literal)] at h
  rw [← labelBytes k,← h]
  simp only [collect_size,List.drop_left' (collect_size m p.pool k.literal),
    List.take_left' (collect_size m (atByte p.pool k.literal) k.label.length)]

theorem Progress.input (h : Progress lo n p m t done) (g : Buffers lo n p)
    (l : LiteralBytes p m) (len : done.length ≤ 48) (k : Part) :
    Quic.ExpandLabel.input (args p k) t = request (secret p m) k := by
  have src : collect t p.secret 32 = secret p m := by
    apply collect_eq
    intro i hi
    exact h.frame _ (g.secret.away hi) (subspan len (fun d =>
      (g.separate _ d).1 (inside g.secret.bound hi)))
  have same : LiteralBytes p t := by
    unfold LiteralBytes at *
    rw [← l]
    apply collect_eq
    intro i hi
    exact h.frame _ (g.literals.away hi) (subspan len (fun d =>
      (g.separate _ d).2 (inside g.literals.bound hi)))
  have lab : (BitVec.ofNat 64 k.label.length).toNat = k.label.length := by cases k <;> decide
  have sz : (BitVec.ofNat 64 k.length).toNat = k.length := by cases k <;> decide
  simp only [Quic.ExpandLabel.input,args,lab,sz,src,literals same,request]
  rfl

theorem beginFrame (frame : ∀ a, ¬within lo n a → t a = m a) :
    Progress lo n p m t [] :=
  ⟨rfl,fun a s _ => frame a s⟩

theorem Progress.append (h : Progress lo n p m t done) (g : Buffers lo n p)
    {xs : List UInt8} (fit : done.length < 48)
    (new : collect u (atByte p.dst done.length) xs.length = xs)
    (keep : ∀ a, ¬within lo n a → ¬within (atByte p.dst done.length) xs.length a → u a = t a) :
    Progress lo n p m u (done ++ xs) := by
  have addr := pos g.output.bound fit
  constructor
  · rw [List.length_append,collect_split,new]
    have same : collect u p.dst done.length = collect t p.dst done.length := by
      apply collect_eq
      intro i hi
      have eq := pos g.output.bound (Nat.lt_trans hi fit)
      apply keep _ (g.output.away (Nat.lt_trans hi fit))
      unfold within
      omega
    rw [same,h.committed]
  · intro a stack far
    rw [List.length_append] at far
    refine (keep a stack ?_).trans (h.frame a stack ?_) <;> unfold within at * <;> omega

theorem Progress.expand (h : Progress lo n p m t done) (g : Buffers lo n p)
    (l : LiteralBytes p m) (le : child ≤ n) (k : Part) (atPos : done.length = k.start)
    (run : Quic.ExpandLabel.Post lo child (args p k) t u) :
    Progress lo n p m u (done ++ derive (secret p m) k) := by
  have fit : done.length < 48 := by rw [atPos]; cases k <;> decide
  have sz : (args p k).length.toNat = k.length := by
    change (BitVec.ofNat 64 k.length).toNat = k.length
    cases k <;> decide
  have dst : (args p k).dst = atByte p.dst done.length := by rw [atPos];rfl
  apply h.append g fit
  · apply List.ext_getElem
    · exact collect_size _ _ _
    intro i a b
    rw [size] at b
    have ans := run.1 i (by rw [sz];exact b)
    rw [h.input g l (Nat.le_of_lt fit) k,dst] at ans
    change (derive (secret p m) k)[i]? = _ at ans
    rw [getElem?_pos _ _ (by rw [size];exact b)] at ans
    simp only [collect,List.getElem_map,List.getElem_range]
    exact (Option.some.inj ans).symm
  · intro a stack far
    apply run.2 a (subspan le stack)
    rw [sz,dst,← size (secret p m) k]
    exact far

theorem Progress.pad (h : Progress lo n p m t done) (g : Buffers lo n p)
    (atPos : done.length = 28) (pad : Padded p t u) :
    Progress lo n p m u (done ++ [0,0,0,0]) := by
  apply h.append g (by omega)
  · rw [atPos]; exact pad.1
  · rw [atPos]; exact fun a _ => pad.2 a

#print axioms Progress.expand
end Quic.DeriveKeys
