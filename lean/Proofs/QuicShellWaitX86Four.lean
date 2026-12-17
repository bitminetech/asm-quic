import Proofs.QuicShellWaitX86Load



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem writeFour {A : Address → Prop} (m : Mem) (a v : Address)
    (grant : ∀ i < 4, A (a + BitVec.ofNat 64 i)) : MemoryFrame A m (m.writeSize .d a v) :=
  fun q no => Quic.HeapAlloc.X86_64.writeN_other m a q v 4
    (fun i lt eq => no (eq ▸ grant i lt))

theorem keepFour {A : Address → Prop} (fr : MemoryFrame A m z) (a : Word)
    (away : ∀ i < 4, ¬ A (a + BitVec.ofNat 64 i)) :
    (z.readSize .d a).setWidth 32 = (m.readSize .d a).setWidth 32 :=
  congrArg (BitVec.setWidth 32) (MemoryFrame.readN fr a 4 away)

open Quic.DerIntGet.X86_64 (storeOther)
open Quic.DerIntGet (address)
private theorem joinByte (n : Nat) (small : n < 8) (v : BitVec 64) :
    (((v >>> (8 : Nat)) <<< (64 - 8*n)) >>> (64 - 8*n)) <<< (8 : Nat) |||
      (v.setWidth 8).setWidth 64 = (v <<< (64 - 8*(n+1))) >>> (64 - 8*(n+1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi, Bool.true_and]
  by_cases low : i < 8
  · simp [low, show 64 - 8*(n+1) + i < 64 by omega]
  · have cut : 64 - 8*n + (i - 8) = 64 - 8*(n+1) + i := by omega
    have left : ¬ 64 - 8*n + (i-8) < 64 - 8*n := by omega
    have right : ¬ 64 - 8*(n+1) + i < 64 - 8*(n+1) := by omega
    have idx : 8 + (64 - 8*n + (i-8) - (64 - 8*n)) = i := by omega
    rw [cut] at left idx
    simp only [low, left, right, idx, Nat.add_sub_cancel_left, cut, decide_false, decide_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_false]

private theorem writeReadShift (n : Nat) (m : Mem) (a : Val) (v : BitVec 64)
    (count : n ≤ 8) :
    (m.writeN a v n).readN a n = (v <<< (64 - 8*n)) >>> (64 - 8*n) := by
  induction n generalizing m a v with
  | zero =>
    simp only [Mem.readN, Nat.mul_zero, Nat.sub_zero]
    simp
  | succ n ih =>
    have apart (i : Nat) (hi : i < n) : a ≠ address (a + 1) i := by
      intro same
      unfold address at same
      have zero : 1#64 + BitVec.ofNat 64 i = 0 := by bv_omega
      have nat := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reducePow, Nat.reduceMod] at nat
      rw [Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show 1+i < 18446744073709551616 by omega)] at nat
      change 1 + i = 0 at nat
      omega
    have byte : ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a = v.setWidth 8 := by
      rw [storeOther _ _ _ _ _ apart]
      simp [Mem.read, Mem.write]
    change ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).readN (a+1) n <<< (8 : Nat) |||
      (((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a).setWidth 64 = _
    rw [ih _ _ _ (by omega), byte]
    exact joinByte n (by omega) v


theorem readFour (m : Mem) (a v : Word) :
    ((m.writeSize .d a v).readSize .d a).setWidth 32 = v.setWidth 32 := by
  change ((m.writeN a v 4).readN a 4).setWidth 32 = _
  rw [writeReadShift _ _ _ _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    show ¬32+j < 32 by omega,show 32+j < 64 by omega,BitVec.getLsbD_eq_getElem (show j < 64 by omega)]

theorem offsetAway {a : Word} {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    plus a i ≠ plus a j := by
  intro eq
  have same := congrArg (fun x : Word => (x-a).toNat) eq
  simp only [plus,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at same
  exact ne same

end Quic.ShellTime.X86_64.WaitProof
