import Proofs.QuicPeerIDOkRISCV64Emit
import Proofs.QuicPeerIDOkRISCV64Align


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

theorem storedByte (t : RAMMachine) (p : Placement) (next a : Address) (d : BitVec 8) :
    (view p (store p t next a 1 d)).byteAt a = d := by
  change ((patchRAM (stage t next) (p.physical a + 0) ((d >>> 0).setWidth 8)).mem[
    (p.physical a).toNat]?).getD 0 = d
  simp [patchRAM_at]

theorem alignedDest (e : Entry p base s perm) (fast : mask s off = 0) (multiple : k % 8 = 0)
    (_bound : k ≤ 128) : (cursor s (off+k)).toNat % 8 = 0 := by
  have src : (host s).toNat % 8 = 0 := tlsAligned e 320 (by decide) (by decide)
  have clear : host s &&& 7#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 3).trans src
  rw [mask,BitVec.and_or_distrib_right,clear,BitVec.or_zero] at fast
  have low := congrArg BitVec.toNat fast
  rw [BitVec.toNat_and] at low
  have start : (cursor s off).toNat % 8 = 0 := (Nat.and_two_pow_sub_one_eq_mod _ 3).symm.trans low
  rw [show cursor s (off+k) = cursor s off + BitVec.ofNat 64 k from (addOffset _ _ _).symm,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem wordKept (e : Entry p base s perm) (h : Keep p s z t off k)
    (fit : off+k+8 ≤ 320) (room : k+8 ≤ 128)
    (ok : writeAt s (cursor s (off+k)) 8) :
    Keep p s z (store p t next (cursor s (off+k)) 8 (rd p t (offset (host s) k))) off (k+8) := by
  apply h.emit e fit room ok
  intro j hj
  exact (mapped_octet _ _ _ hj).symm.trans
    ((congrArg (fun x : Address => x.extractLsb' (8 * j) 8) (storedWord e ok _)).trans
      (mapped_octet _ _ _ hj))

theorem byteKept (e : Entry p base s perm) (h : Keep p s z t off k)
    (fit : off+k+1 ≤ 320) (room : k+1 ≤ 128)
    (ok : writeAt s (cursor s (off+k)) 1) :
    Keep p s z (store p t next (cursor s (off+k)) 1 ((view p t).byteAt (offset (host s) k))) off (k+1) := by
  apply h.emit e fit room ok
  intro j hj
  have eq : j = 0 := by omega
  subst j
  simp only [offset,BitVec.add_zero]
  exact storedByte _ _ _ _ _

theorem incCursor (s : RAMMachine) (off k i : Nat) :
    cursor s (off+k) + BitVec.ofNat 64 i = cursor s (off+(k + i)) := by
  rw [cursor,addOffset,Nat.add_assoc];rfl

theorem decCount (fit : k + i ≤ len) :
    BitVec.ofNat 64 (len-k) + -(BitVec.ofNat 64 i) = BitVec.ofNat 64 (len-(k + i)) := by
  rw [← BitVec.sub_eq_add_neg,subtract (by omega),Nat.sub_sub]

def touch (base : Address) (off : Nat) (wr : Bool) (a : Address) (width : Nat) : Event :=
  ⟨offset base off,fetchWidth (offset base off) off,[(if wr then .write else .read,a,width)]⟩

end Quic.PeerIDOk.RISCV64
