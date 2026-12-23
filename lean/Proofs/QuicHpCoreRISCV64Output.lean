import Proofs.QuicHpCoreRISCV64Return
import Proofs.QuicHpCoreRISCV64Restore

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)


variable {i j : Nat} {next v : Address}

theorem maskGrant (e : Entry p base s perm) (fit : i+8 ≤ 16) (al : i%8 = 0) :
    writeAt p s (offset (mask s) i) 8 :=
  .inr ⟨.inr rfl,i,fit,rfl,alignedOffset _ e.buffers.maskAligned i al⟩

theorem Slots.mask (e : Entry p base s perm) (h : Slots p s t) (fit : i+8 ≤ 16) (al : i%8 = 0) :
    Slots p s (store p t next (offset (mask s) i) 8 v) := by
  intro k hk
  refine Eq.trans ?_ (h k hk)
  apply mapped_agrees
  intro j hj
  apply outside e (maskGrant e fit al)
  intro n hn eq
  have hit : within (stack s) 208 (slot s k + BitVec.ofNat 64 j) := by
    change within _ _ (atByte (atByte (stack s) (8 * k)) j)
    rw [plus];exact (floor e).absolute (by omega)
  rw [eq,offsetPlus] at hit
  exact e.buffers.mask.apart _ (inside e.buffers.mask.bound (show i+n < 16 by omega)) (narrow e hit)

def writtenPair (p : Placement) (base : Address) (s t : RAMMachine) (lo hi : Address) :=
  let a := store p t (offset base 86) (offset (mask s) 0) 8 lo
  store p a (offset base 90) (offset (mask s) 8) 8 hi

theorem writtenWords (e : Entry p base s perm) (lo hi : Address) :
    rd p (writtenPair p base s t lo hi) (mask s) = lo ∧
    rd p (writtenPair p base s t lo hi) (mask s+8) = hi := by
  let a := store p t (offset base 86) (offset (mask s) 0) 8 lo
  constructor
  · have first := storedWord (next:=offset base 86) (t:=t) e (maskGrant (i:=0) e (by decide) (by decide)) lo
    have eq : offset (mask s) 0 = mask s := by simp [offset]
    have low : rd p a (mask s) = lo := (congrArg (rd p a) eq.symm).trans first
    refine Eq.trans ?_ low
    apply mapped_agrees
    intro j hj
    apply outside e (maskGrant (i:=8) e (by decide) (by decide))
    intro k hk same
    rw [offsetPlus] at same
    have := offsetInj (a:=mask s) (i:=j) (j:=8+k) (by omega) (by omega) same
    omega
  · exact storedWord e (maskGrant (i:=8) e (by decide) (by decide)) hi

theorem writtenBytes (e : Entry p base s perm) (lo hi : Address)
    (first : lo = rd p u (slot s 22)) (second : hi = rd p u (slot s 23)) (i : Fin 16) :
    (view p (writtenPair p base s t lo hi)).byteAt (atByte (mask s) i.val) =
      (view p u).byteAt (atByte (slot s 22) i.val) := by
  obtain ⟨low,high⟩ := writtenWords (t:=t) e lo hi
  by_cases front : i.val < 8
  · exact (mapped_octet _ _ _ front).symm.trans
      ((congrArg (fun w : Address => w.extractLsb' (8 * i.val) 8) (low.trans first)).trans (mapped_octet _ _ _ front))
  · have eq (a : Address) : atByte a i.val = atByte (a+8) (i.val-8) := by
      change _ = atByte (atByte a 8) _
      rw [plus,show 8+(i.val-8) = i.val by omega]
    have step : slot s 22 + 8 = slot s 23 := by unfold slot offset;rw [BitVec.add_assoc];rfl
    rw [eq,eq (slot s 22),step]
    have fit : i.val-8 < 8 := by omega
    exact (mapped_octet _ _ _ fit).symm.trans
      ((congrArg (fun w : Address => w.extractLsb' (8 * (i.val-8)) 8) (high.trans second)).trans (mapped_octet _ _ _ fit))

end Quic.HpCore.RISCV64
