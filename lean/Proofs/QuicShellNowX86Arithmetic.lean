import Proofs.QuicShellNowArithmetic
import X86.Semantics

namespace Quic.ShellNow
open X86

theorem uval (x : Val) : Value.uval .q x = x.toNat := by
  change (x &&& BitVec.allOnes 64).toNat = _
  rw [BitVec.and_allOnes]

theorem fullProduct (x : Val) :
    let pair := Value.mulPair .q x 1000000
    Value.dividendU .q pair.2 pair.1 = x.toNat * 1000000 := by
  simp only [Value.mulPair,Value.dividendU,uval,BitVec.toNat_ofNat]
  change (x.toNat * 1000000 / 2^64 % 2^64) * 2^64 +
    (x.toNat * 1000000 % 2^64 % 2^64) = x.toNat * 1000000
  rw [Nat.mod_eq_of_lt (show x.toNat * 1000000 / 2^64 < 2^64 by omega),
    Nat.mod_mod,Nat.mul_comm,Nat.div_add_mod]

theorem wideDivide {r : Reading} (h : Valid r) :
    let pair := Value.mulPair .q r.ticks 1000000
    Value.divPairU .q pair.2 pair.1 r.frequency =
      some (result r,BitVec.ofNat 64 (r.ticks.toNat * 1000000 % r.frequency.toNat)) := by
  have pos := h.positive
  have ok : ¬ (r.ticks.toNat * 1000000 / r.frequency.toNat ≥ 2^Size.q.bits) := Nat.not_le.mpr h.duration
  have eq := fullProduct r.ticks
  dsimp only at eq ⊢
  simp only [Value.divPairU,uval,eq,beq_iff_eq,if_neg (Nat.ne_of_gt pos),if_neg ok]
  rfl

end Quic.ShellNow
