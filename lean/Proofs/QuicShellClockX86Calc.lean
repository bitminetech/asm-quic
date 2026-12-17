import Proofs.QuicShellClockX86Store

import Proofs.QuicShellClockMicros

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem fullVal (x : Val) : Value.uval .q x = x.toNat := by
  change (x &&& BitVec.allOnes 64).toNat = _
  rw [BitVec.and_allOnes]

theorem scaled (x : Val) : (Value.imulPair .q x 1000000).1 = x * 1000000 := by
  have low (v : Int) : BitVec.ofNat 64 ((v % 2^128).toNat % 2^64) = BitVec.ofInt 64 v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_mod]
    change (v % 2^128).toNat % (2^64 : Int).toNat = (v % 2^64).toNat
    rw [← Int.toNat_emod (Int.emod_nonneg _ (by decide)) (by decide),
      Int.emod_emod_of_dvd _ (show (2^64:Int) ∣ 2^128 from ⟨2^64,by decide⟩)]
  have signed : Value.sval .q x = x.toInt := by
    rw [Value.sval,fullVal,BitVec.toInt_eq_toNat_cond]
    change (if x.msb then (x.toNat:Int) - 18446744073709551616 else x.toNat) = _
    simp only [BitVec.msb_eq_decide,decide_eq_true_eq];split <;> split <;> omega
  change BitVec.ofNat 64 (((Value.sval .q x * 1000000) % 2^128).toNat % 2^64) = _
  rw [low,signed,BitVec.ofInt_mul,BitVec.ofInt_toInt];rfl

theorem divideLow (x d : Val) (pos : 0 < d.toNat) :
    Value.divPairU .q 0 x d = some (x / d,x % d) := by
  have ok : ¬ x.toNat / d.toNat ≥ 2^Size.q.bits :=
    Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)
  simp only [Value.divPairU,Value.dividendU,fullVal,beq_iff_eq,if_neg (Nat.ne_of_gt pos),
    show (0:Val).toNat = 0 from rfl,Nat.zero_mul,Nat.zero_add,if_neg ok]
  congr 2 <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show x.toNat / d.toNat < 2^64 from Nat.not_le.mp ok)]
  · rw [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mod_lt _ pos) d.isLt)]

end Quic.ShellTime.X86_64
