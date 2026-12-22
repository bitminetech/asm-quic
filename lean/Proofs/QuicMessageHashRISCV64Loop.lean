import Proofs.QuicMessageHashRISCV64Prepare

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HeapFree.RISCV64 (Condition)
variable {k : Nat}

theorem countNZ (hk : k < 32) : Condition.eq.holds (BitVec.ofNat 64 (32-k)) 0 = false := by
  have ne : BitVec.ofNat 64 (32-k) ≠ 0 := by
    intro eq
    have q := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at q
    change 32-k = 0 at q
    omega
  exact decide_eq_false ne

theorem increment (a : Address) (i k : Nat) :
    offset a (i+k) + sign_extend (m:=64) (1 : BitVec 12) = offset a (i+(k+1)) := by
  rw [← Nat.add_assoc]
  exact addOffset a (i+k) 1

theorem decrement (hk : k < 32) :
    BitVec.ofNat 64 (32-k) + sign_extend (m:=64) (-1 : BitVec 12) = BitVec.ofNat 64 (32-(k+1)) := by
  rw [show 32-k = 32-(k+1)+1 by omega,BitVec.ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem octet (m : LinuxMapping) (a : Address) :
    ((mappedBytes m a 1).zeroExtend 64).setWidth (8 * 1) = m.byteAt a := by
  simp [mappedBytes,BitVec.zeroExtend,BitVec.setWidth_setWidth]

def loopLog (base a : Address) (k : Nat) :=
  [quiet base 122,rd base 124 (offset a (616+k)) 1,wr base 128 (offset a (732+k)) 1,
    quiet base 132,quiet base 134,quiet base 136,quiet base 138]

theorem copyStep (e : Entry p base s perm) (h : CopyAt p base s t k) (hk : k < 32) :
    ∃ u, Path base t (loopLog base (tls s) k) u ∧ CopyAt p base s u (k+1) := by
  have b := h.state.pos.branch e h.size (valid 12 (by decide)) .eq 18 site122
    (dest:=140) (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [countNZ hk,Bool.false_eq_true,if_false] at b
  obtain ⟨p122,a124⟩ := b
  have h124 := h.state.skip a124
  have src := h.src.skip (x:=offset base 124)
  obtain ⟨p124,a128⟩ := h124.pos.load1 e src (.inr (valid 11 (by decide))) 15
    (valid 15 (by decide)) 0 site124 (d:=offset (tls s) (616+k)) (BitVec.add_zero _)
    (.inr ⟨rfl,k,hk,rfl⟩) (Nat.mod_one _)
  have h128 := h124.setReg a128 (by decide) (by decide)
  have dst := carried a128 h.dst.skip (by decide)
  obtain ⟨p128,a132⟩ := h128.pos.store1 e dst (written a128 (by decide)) (.inr (valid 10 (by decide)))
    (.inr (valid 15 (by decide))) 0 site128 (d:=offset (tls s) (732+k)) (BitVec.add_zero _)
    (.inr ⟨rfl,4+k,by omega,by rw [← Nat.add_assoc]⟩) (Nat.mod_one _)
  rw [octet] at p128 a132
  have h132 := h128.copyByte e a132 hk
  obtain ⟨p132,a134⟩ := h132.pos.addi e (retained a132 dst) (.inr (valid 10 (by decide)))
    10 (valid 10 (by decide)) 1 site132
  have h134 := h132.setReg a134 (by decide) (by decide)
  have src' := carried a134 (retained a132 (carried a128 src (by decide))) (by decide)
  obtain ⟨p134,a136⟩ := h134.pos.addi e src' (.inr (valid 11 (by decide))) 11 (valid 11 (by decide)) 1 site134
  have h136 := h134.setReg a136 (by decide) (by decide)
  have size := carried a136 (carried a134 (retained a132 (carried a128 h.size.skip (by decide)))
    (by decide)) (by decide)
  obtain ⟨p136,a138⟩ := h136.pos.addi e size (.inr (valid 12 (by decide))) 12 (valid 12 (by decide)) (-1) site136
  have h138 := h136.setReg a138 (by decide) (by decide)
  obtain ⟨p138,a122⟩ := h138.pos.backward e
  simp only [observe,reg11 src] at p124
  simp only [observe,reg10 dst] at p128
  exact ⟨_,p122.trans (p124.trans (p128.trans (p132.trans (p134.trans (p136.trans p138))))),
    h138.jump a122,
    (carried a138 (carried a136 ((written a134 (by decide)).value (increment _ _ _)) (by decide)) (by decide)).jump,
    (carried a138 ((written a136 (by decide)).value (increment _ _ _)) (by decide)).jump,
    ((written a138 (by decide)).value (decrement hk)).jump⟩

theorem transfer (e : Entry p base s perm) (h : CopyAt p base s t 0) (hk : k ≤ 32) :
    ∃ u, Path base t ((List.range k).flatMap (loopLog base (tls s))) u ∧ CopyAt p base s u k := by
  induction k with
  | zero => exact ⟨t,.done _,h⟩
  | succ k ih =>
    obtain ⟨r,q,g⟩ := ih (by omega)
    obtain ⟨u,w,j⟩ := copyStep e g (by omega)
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨u,q.trans w,j⟩

end Quic.MessageHash.RISCV64
