import Proofs.QuicUnprotectScatter
import Proofs.QuicUnprotectPreserve
import Proofs.QuicInstallKeysMemory

namespace Quic.Unprotect
open Quic.HkdfExtract (Addr within atByte inside plus)
open Quic.ExpandLabel (Reader Span)
open Quic.MaskHeader (lane maskBytes)
open Quic.CrxTouches.Registered (read64)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
variable {p : Args} {lo a : Addr} {n i j : Nat} {m t u : Reader}

theorem laneRead (m : Reader) (a : Addr) (i : Nat) (hi : i < 5) :
    (lane (read64 m a) i).toBitVec = m (atByte a i) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;>
    simp only [lane,read64,atByte,UInt8.toBitVec_ofBitVec,List.range_succ,List.range_zero,
      List.foldl_append,List.foldl_cons,List.foldl_nil] <;>
    apply BitVec.eq_of_getLsbD_eq
  all_goals
    repeat'
      rw [Nat.forall_lt_succ_right]
      constructor
  all_goals simp +decide [BitVec.getLsbD_ofNat,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]

theorem Buffers.window (b : Buffers lo n p) (fit : p.fits) : Span lo n p.window 4 := by
  rw [p.windowAt]
  unfold Args.fits at fit
  exact segment b.packet (by omega) (by omega)

theorem Buffers.maskFree (b : Buffers lo n p) (hit : within p.hp.mask 16 a) :
    ¬within p.hp.sample 16 a :=
  ((b.child (Nat.le_refl _)).separated a hit).2

theorem Masked.packet (h : Masked lo n p m t) (b : Buffers lo n p) (hi : i < p.total.toNat) :
    t (atByte p.buf i) = m (atByte p.buf i) :=
  h.frame _ (b.packet.away hi) fun hit => b.packetFree _ (inside b.packet.bound hi) (b.inWork hit)

theorem Masked.first (h : Masked lo n p m t) (b : Buffers lo n p) (fit : p.fits) :
    t p.buf = m p.buf := by
  unfold Args.fits at fit
  simpa [atByte] using h.packet b (i:=0) (by omega)

theorem Masked.window (h : Masked lo n p m t) (b : Buffers lo n p) (fit : p.fits)
    (hi : i < 4) : t (atByte p.window i) = m (atByte p.buf (p.pn.toNat+i)) := by
  rw [p.windowAt,plus]
  unfold Args.fits at fit
  exact h.packet b (by omega)

theorem Masked.keep (h : Masked lo n p m t) (b : Buffers lo n p)
    (delta : ∀ a, ¬within p.hp.sample 16 a → u a = t a) : Masked lo n p m u := by
  constructor
  · intro i
    exact (delta _ (b.maskFree (inside (b.child (Nat.le_refl _)).mask.bound i.isLt))).trans (h.bytes i)
  · intro a off free
    exact (delta a (by unfold within at *;omega)).trans (h.frame a off free)

theorem Masked.maskWord (h : Masked lo n p m t) : maskBytes (read64 t p.hp.mask) = mask5 p m := by
  ext i hi
  apply UInt8.toBitVec_inj.mp
  simp only [maskBytes,mask5,Quic.HpMask.pinnedAesHeaderMask,Vector.getElem_ofFn,laneRead _ _ i hi]
  exact h.bytes ⟨i,by omega⟩

def lowWidth (x y : BitVec 8) : Addr :=
  (((x ^^^ y).setWidth 64) &&& 3#64) + 1

theorem widthWord (x y : BitVec 8) : lowWidth x y =
    BitVec.ofNat 64 ((width (UInt8.ofBitVec x) (UInt8.ofBitVec y)).val+1) := by
  unfold width lowWidth
  change _ = BitVec.ofNat 64 ((x ^^^ y).toNat%4+1)
  rw [BitVec.ofNat_add]
  apply congrArg (fun z : Addr => z+1)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change ((x ^^^ y).toNat % 2^64 &&& (2^2-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat]
  omega

theorem Masked.width (h : Masked lo n p m t) (b : Buffers lo n p) (fit : p.fits) :
    lowWidth (t p.buf) (t p.hp.mask) = size p m := by
  have mask : t p.hp.mask = (mask5 p m)[0].toBitVec := by
    have eq := h.bytes ⟨0,by decide⟩
    simpa [atByte,mask5,block,Quic.HpMask.pinnedAesHeaderMask,Quic.HpMask.block] using eq
  rw [h.first b fit,mask,widthWord]
  simp [size,Args.packet,atByte]

end Quic.Unprotect
