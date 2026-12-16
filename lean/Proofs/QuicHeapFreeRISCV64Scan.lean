import Proofs.QuicHeapFreeRISCV64Zero

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (blockBytes)
open Quic.Put24.Contract (Load)

def scanTrace (p : Buffers) : Nat → List Event
  | 0 => [plain p 24, plain p 28]
  | n+1 => [plain p 24, plain p 28, plain p 32, plain p 34, plain p 36] ++ scanTrace p n

theorem low_bit_pow (n : Nat) (hi : n < 64) :
    (BitVec.ofNat 64 (blockBytes n)) &&& 1 = if n = 0 then 1 else 0 := by
  have finite : ∀ k : Fin 64, (BitVec.ofNat 64 (blockBytes k.val)) &&& 1 =
      if k.val = 0 then 1 else 0 := by decide +kernel
  exact finite ⟨n, hi⟩

theorem shift_pow (n : Nat) (hi : n+1 < 64) :
    (BitVec.ofNat 64 (blockBytes (n+1))) >>> (1 : Nat) = BitVec.ofNat 64 (blockBytes n) := by
  have finite : ∀ k : Fin 63, (BitVec.ofNat 64 (blockBytes (k.val+1))) >>> (1 : Nat) =
      BitVec.ofNat 64 (blockBytes k.val) := by decide +kernel
  exact finite ⟨n, by omega⟩

theorem shift_one_pow (n : Nat) (hi : n < 64) :
    (1 : Address) <<< (Sail.BitVec.extractLsb (BitVec.ofNat 64 n) 5 0).toNat =
      BitVec.ofNat 64 (blockBytes n) := by
  have finite : ∀ k : Fin 64, (1 : Address) <<<
      (Sail.BitVec.extractLsb (BitVec.ofNat 64 k.val) 5 0).toNat =
        BitVec.ofNat 64 (blockBytes k.val) := by decide +kernel
  exact finite ⟨n, hi⟩

theorem shift_head_order (n : Nat) (hi : n < 64) :
    (BitVec.ofNat 64 n) <<< (3 : Nat) = BitVec.ofNat 64 (n*8) := by
  have finite : ∀ k : Fin 64, (BitVec.ofNat 64 k.val) <<< (3 : Nat) =
      BitVec.ofNat 64 (k.val*8) := by decide +kernel
  exact finite ⟨n, hi⟩

theorem word_ofNat {n : Nat} (h : n < 2^64) :
    (BitVec.ofNat 64 n).toNat = n := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h)

theorem word_set_keep {s : RAMMachine} {base : Address} {off dst src : Nat} {val cur : Address}
    (h : HasWord s src cur) (other : xreg src ≠ xreg dst) :
    HasWord (regStep base off s dst val) src cur := by
  have all : ∀ n, xreg n ≠ .PC ∧ xreg n ≠ .nextPC := by
    intro n
    unfold xreg
    split <;> decide
  exact regStep_keeps h other (all src).1 (all src).2

theorem word_jump_keep {s : RAMMachine} {base : Address} {off n : Nat} {dest v : Address}
    (h : HasWord s n v) : HasWord (jumpStep base off s dest) n v := by
  apply jump_keeps h <;> unfold xreg <;> split <;> decide

theorem word_skip_keep {s : RAMMachine} {base : Address} {off n : Nat} {v : Address}
    (h : HasWord s n v) : HasWord (skipStep base off s) n v := by
  apply skip_keeps h <;> unfold xreg <;> split <;> decide

theorem word_store_keep {s : RAMMachine} {base : Address} {off n w : Nat} {v p : Address}
    {data : BitVec (8*w)} (h : HasWord s n v) :
    HasWord (storeStep base off s p w data) n v := by
  apply store_keeps h <;> unfold xreg <;> split <;> decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
theorem scan_round {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    (n count : Nat) (bound : n+count < 64) {s : RAMMachine}
    (atPoint : At (a := a) load s 24) (power : HasWord s 15 (BitVec.ofNat 64 (blockBytes n)))
    (countWord : HasWord s 6 (BitVec.ofNat 64 count)) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (scanTrace p n) s t ∧ At (a := a) load t 38 ∧
      HasWord t 6 (BitVec.ofNat 64 (count+n)) ∧ t.mem = s.mem ∧
      ∀ k word, xreg k ≠ .x6 → xreg k ≠ .x15 → xreg k ≠ .x16 → HasWord s k word → HasWord t k word := by
  dsimp only
  let p := buffers load.actualEntry a
  induction n generalizing s count with
  | zero =>
    let u := regStep p.entry 24 s 16 1
    have first := one_andi entry (src := 15) (dst := 16) atPoint (by decide)
      (by decide) (by decide) (BitVec.ofNat 64 (blockBytes 0)) power 1 rfl
    have p1 : Tracked p.entry [plain p 24] s u ∧ At (a := a) load u 28 := first
    have p2 := one_branch entry (off := 28) (target := 38) (lhs := 16) (rhs := 0) p1.2 (by decide)
      .ne 10 1 0 (by decide) (by decide) (word_set (by decide) 1) (by rfl) rfl
      (pc_relative _ _ (by decide)) (by decide)
    have taken : Condition.holds .ne 1 0 = true := by decide
    simp only [taken, if_true] at p2
    refine ⟨_, tracked_append p1.1 p2.1, p2.2,
      word_jump_keep (word_set_keep countWord (by decide)), rfl, ?_⟩
    intro k word _ _ keep h
    exact word_jump_keep (word_set_keep h keep)
  | succ n ih =>
    let u := regStep p.entry 24 s 16 0
    let v := skipStep p.entry 28 u
    let w := regStep p.entry 32 v 15 (BitVec.ofNat 64 (blockBytes n))
    let x := regStep p.entry 34 w 6 (BitVec.ofNat 64 (count+1))
    let y := jumpStep p.entry 36 x (address p.entry 24)
    have first := one_andi entry (src := 15) (dst := 16) atPoint (by decide)
      (by decide) (by decide) (BitVec.ofNat 64 (blockBytes (n+1))) power 1 rfl
    have compute : (BitVec.ofNat 64 (blockBytes (n+1))) &&& sign_extend (m := 64) (1 : BitVec 12) = 0 := by
      change (BitVec.ofNat 64 (blockBytes (n+1))) &&& 1 = _
      simpa only [Nat.succ_ne_zero, if_false] using low_bit_pow (n+1) (by omega)
    rw [compute] at first
    have f : Tracked p.entry [plain p 24] s u ∧ At (a := a) load u 28 := first
    have g := one_branch entry (off := 28) (target := 38) (lhs := 16) (rhs := 0) f.2 (by decide)
      .ne 10 0 0 (by decide) (by decide) (word_set (by decide) 0) (by rfl) rfl
      (pc_relative _ _ (by decide)) (by decide)
    have untaken : Condition.holds .ne 0 0 = false := by decide
    simp only [untaken, Bool.false_eq_true, if_false] at g
    have third := one_srli entry (off := 32) (src := 15) (dst := 15) g.2 (by decide) (by decide)
      (by decide) (BitVec.ofNat 64 (blockBytes (n+1)))
      (word_skip_keep (word_set_keep power (by decide))) 1 rfl
    have half : (BitVec.ofNat 64 (blockBytes (n+1))) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (blockBytes n) :=
      shift_pow n (by omega)
    rw [half] at third
    have fourth := one_addi entry (off := 34) (src := 6) (dst := 6) third.2 (by decide) (by decide)
      (by decide) (BitVec.ofNat 64 count)
      (word_set_keep (word_skip_keep (word_set_keep countWord (by decide))) (by decide)) 1 rfl
    have sum : BitVec.ofNat 64 count + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (count+1) := add_word _ _
    rw [sum] at fourth
    have fifth := one_jal entry (off := 36) (dest := 24) fourth.2 (by decide) (-12) rfl
      (pc_relative _ _ (by decide)) (by decide)
    have y15 : HasWord y 15 (BitVec.ofNat 64 (blockBytes n)) :=
      word_jump_keep (word_set_keep (word_set (by decide) _) (by decide))
    have y6 : HasWord y 6 (BitVec.ofNat 64 (count+1)) := word_jump_keep (word_set (by decide) _)
    obtain ⟨t, tail, atEnd, finalCount, mem, keep⟩ := ih (count+1) (by omega) fifth.2 y15 y6
    have ts := tracked_append f.1 (tracked_append g.1 (tracked_append third.1
      (tracked_append fourth.1 (tracked_append fifth.1 tail))))
    refine ⟨t, ts, atEnd, ?_, mem, ?_⟩
    · simpa only [show (count+1)+n = count+(n+1) by omega] using finalCount
    · intro k word neq6 neq15 neq16 init
      exact keep k word neq6 neq15 neq16
        (word_jump_keep (word_set_keep (word_set_keep (word_skip_keep (word_set_keep init neq16)) neq15) neq6))

end Quic.HeapFree.RISCV64
