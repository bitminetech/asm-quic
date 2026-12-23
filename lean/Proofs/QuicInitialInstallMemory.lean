import Expected.QuicInitialInstallMemory
import Proofs.QuicDeriveKeysMemory
import Proofs.QuicInitialInstallReference

import Proofs.QuicInstallKeysMemory
import Proofs.QuicInitialDeriveReference

namespace Quic.InitialInstall
open Quic.InstallKeys (Direction wordSame)

open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader collect Span collect_eq collect_split collect_size)
open Quic.DeriveKeys (pos slice subspan)
open Quic.CrxTouches.Registered (read64)
variable {lo a : Addr} {n child : Nat} {p : Args} {m t u : Reader} {done : List UInt8}

theorem Buffers.out (g : Buffers lo n p) : Span lo n (output p) 96 :=
  slice g.space (by decide) (by decide) (Nat.le_refl _)

theorem Buffers.part (g : Buffers lo n p) (d : Direction) {a : Addr}
    (w : within (atByte (record p) d.start) 48 a) : within (output p) 96 a := by
  have eq := pos g.space.bound (i:=d.start) (by cases d <;> decide)
  unfold output within
  unfold within at w
  rw [pos g.space.bound (by decide)]
  cases d <;> simp [Direction.start] at eq w <;> omega

theorem beginFrame (frame : ∀ a, ¬within lo n a → t a = m a) :
    Progress lo n p m t [] := ⟨rfl,fun a h _ => frame a h⟩

variable {count : Nat}

theorem Progress.roleEq (h : Progress lo n p m t done) (g : Buffers lo n p)
    (len : done.length ≤ 96) : role p t = role p m := by
  apply wordSame
  intro i hi
  apply h.frame _ (g.role.away hi)
  exact subspan len (fun hit => (g.separate _ (.inr hit)).2.2 (inside g.role.bound hi))

theorem Progress.append (h : Progress lo n p m t done) (g : Buffers lo n p)
    (d : Direction) (atPos : 272 + done.length = d.start)
    (written : collect u (atByte (record p) d.start) 48 = material (input p count m) d)
    (outside : ∀ a, ¬within (atByte (record p) d.start) 48 a → u a = t a) :
    Progress lo n p m u (done ++ material (input p count m) d) := by
  have bound : d.start ≤ 320 := by cases d <;> decide
  have fit : done.length < 96 := by omega
  have eq : atByte (record p) d.start = atByte (output p) done.length := by
    rw [output,plus,atPos]
  have addr := pos g.out.bound fit
  rw [eq] at written outside
  have len : (material (input p count m) d).length = 48 := Quic.InitialDerive.keysSize _ _
  constructor
  · rw [List.length_append,len,collect_split,written]
    have same : collect u (output p) done.length = collect t (output p) done.length := by
      apply collect_eq
      intro i hi
      have loc := pos g.out.bound (Nat.lt_trans hi fit)
      apply outside
      unfold within
      omega
    rw [same,h.committed]
  · intro a stack far
    rw [List.length_append,len] at far
    refine (outside a ?_).trans (h.frame a stack ?_) <;> unfold within at * <;> omega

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
    (h : Progress lo n p m t (reference (input p count m)).keys)
    (written : read64 u (record p) = read64 t (record p) ||| 3)
    (outside : ∀ a, ¬within (record p) 8 a → u a = t a) : Post lo n p count m u := by
  have len := size (input p count m)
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

end Quic.InitialInstall
