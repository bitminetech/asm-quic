import Proofs.QuicExpandLabelRISCV64Emit
import Proofs.QuicExpandLabelRISCV64Align
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

theorem storedByte (t : RAMMachine) (p : Placement) (next a : Address) (d : BitVec 8) :
    (view p (store p t next a 1 d)).byteAt a = d := by
  change ((patchRAM (stage t next) (p.physical a + 0) ((d >>> 0).setWidth 8)).mem[
    (p.physical a).toNat]?).getD 0 = d
  simp [patchRAM_at]

theorem wordKept (e : Entry p base s perm) (h : Keep tag p src s z t off k)
    (span : ReadSpan p s src off len) (fit : k+8 ≤ len) (pos : At p base s t pc)
    (ok : writeAt p s (cursor (stack s) (off+k)) 8) :
    Keep tag p src s z (store p t next (cursor (stack s) (off+k)) 8 (rd p t (offset src k))) off (k+8) := by
  apply h.emit e span fit ok pos
  intro j hj
  exact (mapped_octet _ _ _ hj).symm.trans
    ((congrArg (fun x : Address => x.extractLsb' (8 * j) 8) (storedWord e ok _)).trans
      (mapped_octet _ _ _ hj))

theorem byteKept (e : Entry p base s perm) (h : Keep tag p src s z t off k)
    (span : ReadSpan p s src off len) (fit : k+1 ≤ len) (pos : At p base s t pc)
    (ok : writeAt p s (cursor (stack s) (off+k)) 1) :
    Keep tag p src s z (store p t next (cursor (stack s) (off+k)) 1 ((view p t).byteAt (offset src k))) off (k+1) := by
  apply h.emit e span fit ok pos
  intro j hj
  have eq : j = 0 := by omega
  subst j
  simp only [offset,BitVec.add_zero]
  exact storedByte _ _ _ _ _

theorem incCursor (s : Address) (off k i : Nat) :
    cursor s (off+k) + BitVec.ofNat 64 i = cursor s (off+(k + i)) := by
  rw [cursor,addOffset,Nat.add_assoc];rfl

theorem decCount (fit : k + i ≤ len) :
    BitVec.ofNat 64 (len-k) + -(BitVec.ofNat 64 i) = BitVec.ofNat 64 (len-(k + i)) := by
  rw [← BitVec.sub_eq_add_neg,subtract (by omega),Nat.sub_sub]

end Quic.ExpandLabel.RISCV64
