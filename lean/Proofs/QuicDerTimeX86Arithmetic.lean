import Proofs.QuicDerTimeX86DayTests
import Proofs.QuicDerTimeX86ClockTests

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem fullVal (x : Address) : Value.uval .q x = x.toNat := by
  change (x &&& BitVec.allOnes 64).toNat = _
  rw [BitVec.and_allOnes]

theorem scaled (x y : Address) : (Value.imulPair .q x y).1 = x * y := by
  have low (v : Int) : BitVec.ofNat 64 ((v % 2^128).toNat % 2^64) = BitVec.ofInt 64 v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat,Nat.mod_mod]
    change (v % 2^128).toNat % (2^64 : Int).toNat = (v % 2^64).toNat
    rw [← Int.toNat_emod (Int.emod_nonneg _ (by decide)) (by decide),
      Int.emod_emod_of_dvd _ (show (2^64:Int) ∣ 2^128 from ⟨2^64,by decide⟩)]
  have signed (x : Address) : Value.sval .q x = x.toInt := by
    rw [Value.sval,fullVal,BitVec.toInt_eq_toNat_cond]
    change (if x.msb then (x.toNat:Int) - 18446744073709551616 else x.toNat) = _
    simp only [BitVec.msb_eq_decide,decide_eq_true_eq];split <;> split <;> omega
  change BitVec.ofNat 64 (((Value.sval .q x * Value.sval .q y) % 2^128).toNat % 2^64) = _
  rw [low,signed,signed,BitVec.ofInt_mul,BitVec.ofInt_toInt,BitVec.ofInt_toInt]

theorem divideLow (x d : Address) (pos : 0 < d.toNat) :
    Value.divPairU .q 0 x d = some (x / d,x % d) := by
  have ok : ¬ x.toNat / d.toNat ≥ 2^Size.q.bits :=
    Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)
  simp only [Value.divPairU,Value.dividendU,fullVal,beq_iff_eq,if_neg (Nat.ne_of_gt pos),
    show (0:Address).toNat = 0 from rfl,Nat.zero_mul,Nat.zero_add,if_neg ok]
  congr 2 <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_udiv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show x.toNat / d.toNat < 2^64 from Nat.not_le.mp ok)]
  · rw [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
      (Nat.lt_trans (Nat.mod_lt _ pos) d.isLt)]

open EthLib.Networking.Libp2p.Tls

theorem ordinary (y : Nat) (m : Address) (lo : 1 ≤ m.toNat)
    (hi : m.toNat ≤ 12) (ne : m ≠ 2#64) :
    Value.trunc .d (Value.trunc .d (Value.trunc .d (Value.trunc .d ((m >>> 3) ^^^ m) &&& 1#64)) + 30) =
      BitVec.ofNat 64 (monthDays y m.toNat) := by
  have cases : m = 1#64 ∨ m = 3#64 ∨ m = 4#64 ∨ m = 5#64 ∨ m = 6#64 ∨ m = 7#64 ∨ m = 8#64 ∨ m = 9#64 ∨ m = 10#64 ∨ m = 11#64 ∨ m = 12#64 := by bv_omega
  rw [nonFeb y _ lo hi (by bv_omega)]
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.DerTime.X86_64
