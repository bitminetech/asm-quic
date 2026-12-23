import Proofs.QuicUnprotectGather
namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader Span)
open Quic.MaskHeader (lane referenceWord)
open Quic.CrxTouches.Registered (read64)
variable {p : Args} {lo a : Addr} {n i j k : Nat} {m t u : Reader}


theorem Buffers.headBound (b : Buffers lo n p) : p.hp.sample.toNat+8 ≤ 2^64 := by
  have := b.dst.bound;omega

theorem Buffers.maskBound (b : Buffers lo n p) : p.hp.mask.toNat+8 ≤ 2^64 := by
  have := (b.child (Nat.le_refl _)).mask.bound;omega

theorem Buffers.headAway (b : Buffers lo n p) (hi : i < 8) :
    ¬within lo n (atByte p.hp.sample i) := b.dst.away (by omega)

theorem Buffers.countSep (b : Buffers lo n p) (hi : i < 8) (hj : j < 8) :
    atByte p.count i ≠ atByte p.hp.sample j :=
  fun eq => b.countFree (inside b.count.bound hi) (eq.symm ▸ inside b.headBound hj)

theorem Buffers.maskSep (b : Buffers lo n p) (hi : i < 8) (hj : j < 8) :
    atByte p.hp.mask i ≠ atByte p.hp.sample j :=
  fun eq => b.maskFree (inside (b.child (Nat.le_refl _)).mask.bound (by omega))
    (eq.symm ▸ inside b.dst.bound (by omega))

theorem Buffers.inPacket (b : Buffers lo n p) (fit : p.fits) (hit : within p.window 4 a) :
    within p.buf p.total.toNat a := by
  rw [Args.windowAt] at hit
  unfold Args.fits at fit
  exact subrange b.packet.bound (by omega) hit

structure Scattering (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (i : Nat) : Prop where
  valid : ∃ x y, Gathered p m x y ∧
    read64 t p.hp.sample = referenceWord x (size p m) y
  window : ∀ j < i, t (atByte p.window j) = t (atByte p.hp.sample (1+j))
  frame : ∀ a, ¬within lo n a → ¬within p.hp.sample 32 a → ¬within p.window 4 a → t a = m a

theorem Gathering.returned (h : Gathering lo n p m t 4)
    (result : read64 u p.hp.sample =
      referenceWord (read64 t p.hp.sample) (read64 t p.count) (read64 t p.hp.mask))
    (same : ∀ a, ¬within p.hp.sample 8 a → u a = t a) : Scattering lo n p m u 0 := by
  rw [h.width] at result
  exact ⟨⟨_,_,h.done,result⟩,fun _ bad => by omega,fun a off free _ =>
    (same _ (by unfold within at *;omega)).trans (h.masked.frame _ off free)⟩

theorem Buffers.keepHead (b : Buffers lo n p) (fit : p.fits)
    (same : ∀ a, ¬within p.window 4 a → u a = t a) (hi : i < 8) :
    u (atByte p.hp.sample i) = t (atByte p.hp.sample i) :=
  same _ fun hit => b.packetFree _ (b.inPacket fit hit) (b.inWork (inside b.scratch.bound (by omega)))

theorem Scattering.advance (h : Scattering lo n p m t i) (b : Buffers lo n p) (fit : p.fits)
    (written : ∀ j < k, u (atByte p.window j) = t (atByte p.hp.sample (1+j)))
    (same : ∀ a, ¬within p.window 4 a → u a = t a) (hk : k ≤ 4) : Scattering lo n p m u k := by
  obtain ⟨x,y,g,word⟩ := h.valid
  exact ⟨⟨x,y,g,(Quic.InstallKeys.wordSame (fun _ hi => b.keepHead fit same hi)).trans word⟩,
    fun j hj => (written j hj).trans (b.keepHead fit same (by omega)).symm,
    fun a off free outside => (same a outside).trans (h.frame a off free outside)⟩

theorem Scattering.push (h : Scattering lo n p m t i) (b : Buffers lo n p) (fit : p.fits)
    (hi : i < 4) (written : u (atByte p.window i) = t (atByte p.hp.sample (1+i)))
    (same : ∀ a, a ≠ atByte p.window i → u a = t a) : Scattering lo n p m u (i+1) := by
  have room := (b.window fit).bound
  apply h.advance b fit _ (fun a off => same _ fun eq => off (eq.symm ▸ inside room hi)) (by omega)
  intro j hj
  by_cases eq : j = i
  · subst j;exact written
  refine (same _ ?_).trans (h.window j (by omega))
  intro bad
  have := congrArg BitVec.toNat bad
  rw [index room hi,index room (show j < 4 by omega)] at this
  omega

theorem Scattering.finish (h : Scattering lo n p m t 4) (b : Buffers lo n p) (fit : p.fits)
    (first : u p.buf = t p.hp.sample) (same : ∀ a, a ≠ p.buf → u a = t a) :
    Post lo n p m u 0 := by
  obtain ⟨x,y,g,word⟩ := h.valid
  apply commit b fit g
  rw [←word]
  refine ⟨?_,?_,fun a off free ne out => (same a ne).trans (h.frame a off free out)⟩
  · rw [laneRead _ _ _ (by decide)];simpa [atByte] using first
  · intro i hi ne
    rw [laneRead _ _ _ (by omega)]
    exact (same _ ne).trans (h.window i hi)

end Quic.Unprotect
