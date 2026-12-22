import Proofs.QuicPeerIDOkRISCV64Copy
import Proofs.QuicPeerIDOkRISCV64CompareSites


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

theorem At.upper (h : At p base s t 222) (e : Entry p base s perm) :
    let u := set t (offset base 224) 5 8192
    Path base t [quiet base 222] u ∧ At p base s u 224 := by
  apply h.setReg e site222
  change (execute_UTYPE 2 (r 5) .LUI).run _ = _
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 5 (valid _ (by decide)) _]
  rfl

theorem At.shift (h : At p base s t 226) (e : Entry p base s perm) (v : HasWord t 5 8210) :
    let u := set t (offset base 228) 5 0x2012000000000000
    Path base t [quiet base 226] u ∧ At p base s u 228 := by
  apply h.setReg e site226
  have ra := stage_reads (offset base 228) 5 _ (.inr (valid _ (by decide))) v
  change (rX_bits (r 5)).run _ = _ at ra
  change (execute_SHIFTIOP 48 (r 5) (r 5) .SLLI).run (stage t (offset base 228)) = _
  simp only [execute_SHIFTIOP,run_bind,ra,run_pure]
  erw [xregWrite _ 5 (valid _ (by decide)) _]
  rfl

theorem At.diff (h : At p base s t (equalOff+14)) (e : Entry p base s perm)
    (l : HasWord t 15 x) (rgt : HasWord t 16 y) :
    let u := set t (offset base (equalOff+18)) 15 (x ^^^ y)
    Path base t [quiet base (equalOff+14)] u ∧ At p base s u (equalOff+18) := by
  apply h.setReg e equal14
  have ra := stage_reads (offset base (equalOff+18)) _ _ (.inr (valid _ (by decide))) l
  have rb := stage_reads (offset base (equalOff+18)) _ _ (.inr (valid _ (by decide))) rgt
  change (rX_bits (r 15)).run _ = _ at ra
  change (rX_bits (r 16)).run _ = _ at rb
  change (execute_RTYPE (r 16) (r 15) (r 15) .XOR).run (stage t (offset base (equalOff+18))) = _
  simp only [execute_RTYPE,run_bind,ra,rb,run_pure]
  erw [xregWrite _ 15 (valid _ (by decide)) _]
  rfl

theorem At.isZero {acc : Address} (h : At p base s t (equalOff+28)) (e : Entry p base s perm)
    (v : HasWord t 14 acc) :
    let u := set t (offset base (equalOff+32)) 14 (if acc = 0 then 1 else 0)
    Path base t [quiet base (equalOff+28)] u ∧ At p base s u (equalOff+32) := by
  apply h.setReg e equal28
  have ra := stage_reads (offset base (equalOff+32)) 14 _ (.inr (valid _ (by decide))) v
  change (rX_bits (r 14)).run _ = _ at ra
  have comparison : zero_extend (m := 64) (bool_to_bit (zopz0zI_u acc 1)) =
      (if acc = 0 then 1 else 0) := by
    by_cases zero : acc = 0
    · subst acc
      decide +kernel
    · have bits : acc.toNat ≠ 0 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
      have large : ¬ (acc.toNat < 1) := by omega
      have off : zopz0zI_u acc 1 = false := by
        unfold zopz0zI_u
        rw [Bool.eq_false_iff]
        change decide (Int.ofNat acc.toNat < 1) ≠ true
        intro equal
        have impossible : Int.ofNat acc.toNat < Int.ofNat 1 := of_decide_eq_true equal
        exact large (Int.ofNat_lt.mp impossible)
      rw [if_neg zero, off]
      rfl
  change (execute_ITYPE 1 (r 14) (r 14) .SLTIU).run (stage t (offset base (equalOff+32))) = _
  simp only [execute_ITYPE, run_bind, ra, run_pure]
  rw [show sign_extend (m := 64) (1 : BitVec 12) = (1 : Address) by decide +kernel,comparison]
  erw [xregWrite _ 14 (valid _ (by decide)) _]
  rfl

end Quic.PeerIDOk.RISCV64
