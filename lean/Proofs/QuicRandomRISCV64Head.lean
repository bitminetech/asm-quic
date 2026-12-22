import Expected.QuicRandomRISCV64Outcome
import Proofs.QuicRandomRISCV64Push


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {off off' i j k n : Nat} {next v x y : Address}

theorem written (_pos : At p base s (set t next k v) off') (nz : k ≠ 0) :
    HasWord (set t next k v) k v := wrote _ _ _ _ nz

theorem carried (_pos : At p base s (set t next k v) off') (h : HasWord t j x)
    (ne : xreg j ≠ xreg k) : HasWord (set t next k v) j x := h.keep ne

theorem Head.pos (h : Head p base s off n t) : At p base s t 32 := ⟨h.pc,h.frame⟩

def pre (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++ [quiet base 28,quiet base 30]

theorem beginPath (e : Entry p base s perm) :
    ∃ t, Path base s (pre base s) t ∧ Head p base s 0 (size s) t ∧
      rd p t (counter s) = rd p s (counter s) := by
  obtain ⟨v,path,h⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨p28,a30⟩ := h.pos.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 10 (by decide)))
    18 (valid 18 (by decide)) site28
  simp only [show (0 : Address) + dst s = dst s by simp] at p28 a30
  obtain ⟨p30,a32⟩ := a30.addReg e (zero _) (carried a30 h.arg2 (by decide)) (.inl rfl)
    (.inr (valid 11 (by decide))) 19 (valid 19 (by decide)) site30
  simp only [show (0 : Address) + request s = request s by simp] at p30 a32
  refine ⟨_,path.trans (p28.trans p30),⟨a32.pc,?_,?_,?_,?_,Nat.zero_add _,?_,a32.frame,h.slots⟩,?_⟩
  · exact carried a32 (carried a30 h.sp (by decide)) (by decide)
  · exact carried a32 (carried a30 (h.regs 10 (by decide)) (by decide)) (by decide)
  · rw [show offset (dst s) 0 = dst s by simp [offset]]
    have cur := carried a32 (written a30 (by decide)) (by decide)
    exact cur
  · rw [size,BitVec.ofNat_toNat]
    exact written a32 (by decide)
  · repeat apply Native.initialized_put
    exact h.init
  · change rd p v (counter s) = _
    apply mapped_agrees
    intro i hi
    exact view_agrees h.frame _ (e.counterSep _ hi).1

theorem Head.test (h : Head p base s off n t) (e : Entry p base s perm) :
    let u := if n = 0 then jumped t (offset base 36) (offset base 188)
      else skipped t (offset base 36)
    Path base t [quiet base 32] u ∧ At p base s u (if n = 0 then 188 else 36) := by
  have ext := h.extent
  have fit := BitVec.isLt (request s)
  unfold size at ext
  have eq : BitVec.ofNat 64 n = 0 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have test := h.pos.branch (dest:=188) e (show HasWord t 19 (BitVec.ofNat 64 n) from h.rem)
    (.inr (valid 19 (by decide))) (zero t) (.inl rfl) .eq 156 site32
    (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at test
  exact test

end Quic.Random.RISCV64
