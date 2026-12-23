import Proofs.QuicUnprotectLanes

namespace Quic.Unprotect
open Quic.MaskHeader
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader)

variable {lo x y : Addr} {n : Nat} {p : Args} {m t : Reader}

/-- The three words presented to quic_mask_header. The width is stored separately. -/
structure Gathered (p : Args) (m : Reader) (x y : Addr) : Prop where
  first : lane x 0 = p.packet m 0
  bytes : ∀ i < 4, lane x (1+i) = p.packet m (p.pn.toNat+i)
  mask : maskBytes y = mask5 p m

structure Scattered (lo : Addr) (n : Nat) (p : Args) (m t : Reader) (z : Addr) : Prop where
  first : t p.buf = (lane z 0).toBitVec
  window : ∀ i < 4, atByte p.window i ≠ p.buf → t (atByte p.window i) = (lane z (1+i)).toBitVec
  frame : ∀ a, ¬within lo n a → ¬within p.hp.sample 32 a →
    a ≠ p.buf → ¬within p.window 4 a → t a = m a

theorem maskShift (long : Bool) (w : Fin 4) (mask : Vector UInt8 5) (off i : Nat)
    (pos : off+i ≠ 0) :
    Pinned.maskByte long 1 w mask (1+i) = Pinned.maskByte long off w mask (off+i) := by
  unfold Pinned.maskByte
  rw [if_neg (by omega),if_neg pos]
  split <;> split
  · simp
  all_goals first | rfl | omega

theorem commit (b : Buffers lo n p) (fit : p.fits) (g : Gathered p m x y)
    (done : Scattered lo n p m t (referenceWord x (size p m) y)) : Post lo n p m t 0 := by
  have yes : p.expected m = (0,unmask (p.packet m) p.pn.toNat (mask5 p m)) := by
    unfold Args.expected result
    unfold Args.fits at fit
    rw [if_pos fit]
    rfl
  unfold Args.fits at fit
  have atWindow : p.window.toNat = p.buf.toNat+p.pn.toNat := by
    rw [p.windowAt,index b.packet.bound (by omega)]
  refine ⟨by rw [yes];rfl,?_,?_,by simp⟩
  · intro i hi
    rw [yes]
    change UInt8.ofBitVec (t (atByte p.buf i)) = unmask _ _ _ _
    by_cases zero : i = 0
    · subst i
      rw [show atByte p.buf 0 = p.buf by simp [atByte],done.first,laneResult _ _ _ _ (by decide),
        g.first,g.mask,(width_ok _ _).2]
      simp [unmask,Pinned.maskByte]
    have distinct : atByte p.buf i ≠ p.buf := by
      intro eq
      have h := index b.packet.bound hi
      rw [eq] at h
      omega
    by_cases inPN : p.pn.toNat ≤ i ∧ i < p.pn.toNat+4
    · let j := i - p.pn.toNat
      have small : j < 4 := by omega
      have idx : i = p.pn.toNat + j := by omega
      have addr : atByte p.buf i = atByte p.window j := by rw [p.windowAt,plus,← idx]
      rw [addr,done.window _ small (addr ▸ distinct),laneResult _ _ _ _ (by omega),g.first,
        g.bytes _ small,← idx,g.mask,(width_ok _ _).2,maskShift _ _ _ p.pn.toNat j (by omega),← idx]
      rfl
    · have off : ¬within p.window 4 (atByte p.buf i) := by
        rw [within,atWindow,index b.packet.bound hi]
        omega
      have free : ¬within p.hp.sample 32 (atByte p.buf i) :=
        fun hit => b.packetFree _ (inside b.packet.bound hi) (b.inWork hit)
      have none : ¬(p.pn.toNat ≤ i ∧ i < p.pn.toNat + ((width (p.packet m 0) (mask5 p m)[0]).val + 1)) := by
        have := (width (p.packet m 0) (mask5 p m)[0]).isLt
        omega
      rw [done.frame _ (b.packet.away hi) free distinct off]
      simp only [unmask,Pinned.maskByte,if_neg zero,dif_neg none]
      simp [Args.packet]
  · intro a off safe
    apply done.frame a off (fun h => safe (.inr h))
    · rintro rfl
      apply safe
      left
      unfold within
      omega
    · intro hit
      rw [p.windowAt] at hit
      exact safe (.inl (subrange b.packet.bound (by omega) hit))

#print axioms commit
end Quic.Unprotect
