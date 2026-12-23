import Proofs.QuicUnprotectFields
namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader Span)
open Quic.MaskHeader (lane referenceWord)
open Quic.CrxTouches.Registered (read64)
variable {p : Args} {lo a : Addr} {n i j k : Nat} {m t u : Reader}

def Args.count (p : Args) := atByte p.hp.sample 8

theorem Buffers.count (b : Buffers lo n p) : Span lo n p.count 8 :=
  segment b.dst (i:=8) (by decide) (by decide)

theorem Buffers.countAt (b : Buffers lo n p) : p.count.toNat = p.hp.sample.toNat+8 :=
  index b.dst.bound (i:=8) (by decide)

theorem Buffers.countAligned (b : Buffers lo n p) : p.count.toNat % 8 = 0 := by
  have := (b.child (Nat.le_refl _)).sampleAligned
  rw [b.countAt];omega

theorem Buffers.countInside (b : Buffers lo n p) (hit : within p.count 8 a) :
    within p.hp.sample 16 a := subrange b.dst.bound (i:=8) (j:=8) (by decide) hit

theorem Buffers.countFree (b : Buffers lo n p) (hit : within p.count 8 a) :
    ¬within p.hp.sample 8 a := by
  rw [within,b.countAt] at hit
  unfold within;omega

theorem Buffers.laneNe (b : Buffers lo n p) (hi : i < 16) (hj : j < 16) (ne : i ≠ j) :
    atByte p.hp.sample i ≠ atByte p.hp.sample j := by
  intro eq
  have diff := congrArg BitVec.toNat eq
  rw [index b.dst.bound hi,index b.dst.bound hj] at diff
  omega

structure Counted (lo : Addr) (n : Nat) (p : Args) (m t : Reader) : Prop where
  masked : Masked lo n p m t
  width : read64 t p.count = size p m

structure Gathering (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (i : Nat) : Prop
    extends Counted lo n p m t where
  first : t p.hp.sample = m p.buf
  window : ∀ j < i, t (atByte p.hp.sample (1+j)) = m (atByte p.buf (p.pn.toNat+j))

theorem Masked.counted (h : Masked lo n p m t) (b : Buffers lo n p)
    (width : read64 u p.count = size p m)
    (same : ∀ a, ¬within p.count 8 a → u a = t a) : Counted lo n p m u :=
  ⟨h.keep b (fun a off => same a (fun hit => off (b.countInside hit))),width⟩

theorem Counted.keep (h : Counted lo n p m t) (b : Buffers lo n p)
    (same : ∀ a, ¬within p.hp.sample 8 a → u a = t a) : Counted lo n p m u := by
  refine ⟨h.masked.keep b (fun a off => same a (by unfold within at *;omega)),?_⟩
  exact (Quic.InstallKeys.wordSame fun i hi =>
    same _ (b.countFree (inside b.count.bound hi))).trans h.width

theorem Counted.beginWindow (h : Counted lo n p m t) (b : Buffers lo n p) (fit : p.fits)
    (first : u p.hp.sample = t p.buf)
    (same : ∀ a, ¬within p.hp.sample 8 a → u a = t a) : Gathering lo n p m u 0 :=
  ⟨h.keep b same,first.trans (h.masked.first b fit),fun _ bad => by omega⟩

theorem Gathering.push (h : Gathering lo n p m t i) (b : Buffers lo n p) (fit : p.fits)
    (hi : i < 4) (written : u (atByte p.hp.sample (1+i)) = t (atByte p.window i))
    (same : ∀ a, a ≠ atByte p.hp.sample (1+i) → u a = t a) :
    Gathering lo n p m u (i+1) := by
  have one : (1+i) < 8 := by omega
  refine ⟨h.toCounted.keep b (fun a off => same a fun eq =>
    off (eq.symm ▸ inside (show p.hp.sample.toNat+8 ≤ 2^64 by have := b.dst.bound;omega) one)),?_,?_⟩
  · refine (same _ ?_).trans h.first
    simpa [atByte] using b.laneNe (i:=0) (j:=1+i) (by decide) (by omega) (by omega)
  · intro j hj
    by_cases eq : j = i
    · subst j;exact written.trans (h.masked.window b fit hi)
    · exact (same _ (b.laneNe (by omega) (by omega) (by omega))).trans (h.window j (by omega))

theorem Gathering.done (h : Gathering lo n p m t 4) :
    Gathered p m (read64 t p.hp.sample) (read64 t p.hp.mask) := by
  refine ⟨?_,?_,h.masked.maskWord⟩
  · apply UInt8.toBitVec_inj.mp
    rw [laneRead _ _ _ (by decide)]
    simp [atByte,Args.packet,h.first]
  · intro i hi
    apply UInt8.toBitVec_inj.mp
    rw [laneRead _ _ _ (by omega)]
    exact h.window _ hi

end Quic.Unprotect
