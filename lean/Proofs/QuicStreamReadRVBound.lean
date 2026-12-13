import Proofs.QuicStreamReadRVSafety

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem capacityLength (l : Load .linuxRV) (s : Guest) : (capacityTrace l s).length ≤ 7 := by
  unfold capacityTrace
  simp only [List.length_append, List.length_cons, List.length_nil]
  repeat' first
    | omega
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil]

theorem setupLength (l : Load .linuxRV) (s : Guest) : (setupTrace l s).length ≤ 19 := by
  unfold setupTrace
  simp only [List.length_append, List.length_cons, List.length_nil]
  repeat' first
    | omega
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil]

theorem headerLength (l : Load .linuxRV) (s : Guest) (bound remaining link : Word) :
    (headerTrace l s bound remaining link).length ≤ 12 := by
  unfold headerTrace
  simp only [List.length_append, List.length_cons, List.length_nil]
  repeat' first
    | omega
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil]

theorem selectionLength (b skip count len : Word) : (selectTrace b skip count len).length ≤ 5 := by
  unfold selectTrace
  simp only [List.length_append, List.length_cons, List.length_nil]
  repeat' first
    | omega
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil]

theorem byteLength (b src dst count : Word) : (byteTrace b src dst count).length ≤ 8 := by
  unfold byteTrace
  simp only [List.length_append, List.length_cons, List.length_nil]
  repeat' first
    | omega
    | split <;> simp only [List.length_cons, List.length_nil]

theorem copyLength (b src dst count : Word) (n : Nat) : (copyTrace b src dst count n).length ≤ 8*n := by
  induction n generalizing src dst count with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [copyTrace, List.length_append]
    have head := byteLength b src dst count
    have tail := ih (src+1) (dst+1) (count-1)
    omega

theorem checkedLength (b pointer dst skip count len : Word) (n : Nat) :
    (checkedTrace b pointer dst skip count len n).length ≤ 7+8*n := by
  have select := selectionLength b skip count len
  have copy := copyLength b (pointer+16+skip) dst count n
  unfold checkedTrace
  simp only [List.length_append]
  repeat' first
    | omega
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil]

theorem loopLength (l : Load .linuxRV) (s : Guest) (bound : Word) :
    ∀ nleft (remaining link dst skip count : Word), remaining.toNat = nleft →
      (loopTrace l s bound remaining link dst skip count).length ≤ 16 + 24*nleft + 8*count.toNat := by
  intro nleft
  induction nleft using Nat.strongRecOn with
  | ind nleft ih =>
    intro remaining link dst skip count remains
    have hd := headerLength l s bound remaining link
    rw [loopTrace]
    simp only [List.length_append]
    split
    · split <;> simp only [retTrace, List.length_append, List.length_cons, List.length_nil] <;> omega
    split
    · split
      · rename_i chk
        let len := read64 s (address (key l s).arena (link.toNat+8))
        let next := read64 s (address (key l s).arena link.toNat)
        let n := min count.toNat (len.toNat-skip.toNat)
        have size : 0 < len.toNat := chk.1
        have le : len.toNat ≤ remaining.toNat := chk.2.1
        have rem := natSub remaining len le
        have dec : (remaining-len).toNat < nleft := by omega
        have boundN : n ≤ count.toNat := Nat.min_le_left _ _
        have nNat : (BitVec.ofNat 64 n).toNat = n :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt boundN count.isLt)
        have count' : (count-BitVec.ofNat 64 n).toNat = count.toNat - n := by
          rw [natSub, nNat]
          rwa [nNat]
        have nextBound := ih _ dec (remaining-len) next (address dst n)
          (BitVec.ofNat 64 (skip.toNat-len.toNat)) (count-BitVec.ofNat 64 n) rfl
        have prefixBound := checkedLength l.actualEntry ((key l s).arena+link) dst skip count len n
        rw [rem, count'] at nextBound
        simp only [List.length_append]
        change (headerTrace l s bound remaining link).length +
          ((checkedTrace l.actualEntry ((key l s).arena+link) dst skip count len n).length +
            (loopTrace l s bound (remaining-len) next (address dst n)
              (BitVec.ofNat 64 (skip.toNat-len.toNat)) (count-BitVec.ofNat 64 n)).length) ≤ _
        omega
      · simp only [retTrace, List.length_cons, List.length_nil]
        omega
    · simp only [retTrace, List.length_cons, List.length_nil]
      omega

theorem invocationLength (l : Load .linuxRV) (s : Guest) :
    (invocationTrace l s).length ≤ workBound (key l s) := by
  have cap := capacityLength l s
  have setup := setupLength l s
  unfold invocationTrace workBound
  dsimp only [keyOf]
  simp only [List.length_append]
  split
  · simp only [retTrace, List.length_cons, List.length_nil]
    omega
  split
  · simp only [retTrace, List.length_cons, List.length_nil]
    omega
  simp only [List.length_append]
  split
  · rename_i valid
    have tail := loopLength l s (initialBound l s) _ (initialRemaining l s) (headWord l s)
      (initialDst l s) (initialSkip l s) (capacityCount l s) rfl
    rw [setupRemaining l s valid] at tail
    have room := ((setupFit l s).mp valid).1.2.2.2
    have count : (capacityCount l s).toNat = (key l s).values.count := rfl
    rw [count] at tail
    omega
  · simp only [retTrace, List.length_cons, List.length_nil]
    omega

end Quic.StreamRead.RISCV64
