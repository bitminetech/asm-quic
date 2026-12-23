import Expected.QuicInitialInstallX86Entry
import Proofs.QuicInitialInstallX86Scalar
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val}

theorem slotNat {base : Val} {s : Cpu} (e : Entry os base s) {n : Nat}
    (fit : n ≤ 153) : (spillAddress s n).toNat = s.regs.rsp.toNat - 8*n := by
  have enough := e.stackLower
  have small : (BitVec.ofNat 64 (8*n)).toNat = 8*n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold spillAddress
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8*n)).toNat ≤ s.regs.rsp.toNat; rw [small]; omega), small]

theorem slotByte {base : Val} {s : Cpu} (e : Entry os base s) {n j : Nat}
    (fit : n ≤ 153) (byte : j < 8) :
    (spillAddress s n + BitVec.ofNat 64 j).toNat = s.regs.rsp.toNat - 8*n + j := by
  have upper := e.stackUpper
  rw [offset_nat, slotNat e fit]
  rw [slotNat e fit]
  omega

theorem writeAway {base : Val} {s : Cpu} (e : Entry os base s) (m : Mem) (v a : Val)
    {n : Nat} (positive : 0 < n) (fit : n ≤ 153) (sep : outside a (s.regs.rsp.toNat - 2136) 2136) :
    (m.writeSize .q (spillAddress s n) v).read a = m.read a := by
  apply writeN_outside
  intro j hj eq
  change j < 8 at hj
  have h := congrArg BitVec.toNat eq
  have enough := e.stackLower
  rw [slotByte e fit hj] at h
  unfold outside at sep
  omega

theorem prologueAway {base : Val} {s : Cpu} (e : Entry os base s) (n : Nat)
    (fit : n ≤ 6) {a : Val} (sep : outside a (s.regs.rsp.toNat - 2136) 2136) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills
    rw [writeAway e _ _ _ (by omega) (by omega) sep]
    exact ih (by omega)

private theorem separate_words {base : Val} {s : Cpu} (e : Entry os base s)
    {i k : Nat} (first : i ≤ 153) (second : k ≤ 153) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq same
  have eq := congrArg BitVec.toNat same
  rw [slotByte e first hj, slotByte e second hq] at eq
  have lower := e.stackLower
  omega

theorem read_other_word {base : Val} {s : Cpu} (e : Entry os base s) (m : Mem)
    (v : Val) {i k : Nat} (first : i ≤ 153) (second : k ≤ 153) (distinct : i ≠ k) :
    (m.writeSize .q (spillAddress s k) v).readSize .q (spillAddress s i) =
      m.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside m _ _ v 8 (separate_words e first second distinct j hj)

theorem savedWord {base : Val} {s : Cpu} (e : Entry os base s) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_word e _ _ (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)



theorem imageLength (os : OS) : (x86Image (win os)).length = 260 := by cases os <;> decide +kernel

theorem imageKept (e : Entry os base s)
    (same : ∀ a, free s a → t.mem.read a = s.mem.read a) :
    readsImage t.mem.read base (x86Image (win os)) := by
  intro i hi
  have k := e.codeSeparate i (by rwa [imageLength] at hi)
  exact (same _ k).trans (e.code _ hi)

end Quic.InitialInstall.X86_64
