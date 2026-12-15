import Expected.QuicSetLossTimerRFCARM64ProbeCall
import Proofs.QuicSetLossTimerRFCARM64PeriodCall
import Proofs.QuicSetLossTimerRFCARM64ProbeDeadline

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (stableImage word_roundtrip write64_canRead write64_readOutside)

set_option maxRecDepth 4000
set_option maxHeartbeats 6500000

private theorem machineResult (input : Quic.PTOPeriodUncapped.PublicWords) :
    let result := Quic.PTOPeriodUncapped.result input
    (result.1 = 0 ↔ ∃ n, result.2 = some n) := by
  unfold Quic.PTOPeriodUncapped.result Quic.PTOPeriodUncapped.period
  dsimp only
  split
  · simp
  · simp

private theorem chunkRead (s : State) (p : Word) (n : Nat) (allowed : s.mem.canRead p n = true) :
    (periodCallMemory s).canRead p n = true := by
  unfold periodCallMemory
  have a := write64_canRead _ (s.sp + 48) p (ptr s 1) n allowed
  split
  · exact a
  · exact write64_canRead _ (s.sp + 56) p _ n a

private theorem chunkStable (s : State) (p : Word) (a : apart p 8 (s.sp + 48) 8)
    (b : apart p 8 (s.sp + 56) 8) :
    (periodCallMemory s).read64 p = s.mem.read64 p := by
  unfold periodCallMemory
  split
  · exact write64_readOutside _ _ _ _ a
  · exact (write64_readOutside _ _ _ _ b).trans (write64_readOutside _ _ _ _ a)

private theorem resultWord (s ret : State) (stack : ret.sp = s.sp)
    (mem : ret.mem = periodCallMemory s)
    (status : ptr ret 0 = (Quic.PTOPeriodUncapped.result (periodInputs s)).1) :
    selectedPeriod ret = probePeriod s := by
  let result := Quic.PTOPeriodUncapped.result (periodInputs s)
  have pair := machineResult (periodInputs s)
  change result.1 = 0 ↔ ∃ n, result.2 = some n at pair
  unfold selectedPeriod probePeriod
  rw [status, stack, mem]
  change (if result.1 = 0 then _ else _) = result.2.getD unset
  cases h : result.2 with
  | none =>
    have failure : result.1 ≠ 0 := by
      intro c
      obtain ⟨n, hn⟩ := pair.mp c
      rw [h] at hn
      contradiction
    rw [if_neg failure]
    rfl
  | some period =>
    rw [if_pos (pair.mpr ⟨period, h⟩)]
    unfold periodCallMemory
    change (match result.2 with
      | none => s.mem.write64 (s.sp + 48) (ptr s 1)
      | some n => (s.mem.write64 (s.sp + 48) (ptr s 1)).write64 (s.sp+56) n).read64
        (s.sp+56) = (some period).getD unset
    rw [h]
    exact word_roundtrip _ _ _

theorem probe_access_equal : ProbeAccessExpected := by
  intro path base s entry
  obtain ⟨start, ret, call, payload, leaf, pc, running, stack, mem, status, kept, bound, conn, idx, dest⟩ :=
    period_access_equal path base s entry.toPeriodCallEntry
  have image : HasImage base ret.mem := by
    rw [mem]
    unfold periodCallMemory
    have next := stableImage (x := ptr s 1) entry.timerImage entry.inputTimerCode
    split
    · exact next
    · exact stableImage next entry.timerOutputCode
  have aligned : ret.spAligned = true := by
    have mask : ret.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [stack, BitVec.toNat_and]
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact entry.stackAligned
    simp [State.spAligned, mask]
  have originSame : originAddress path ret = originAddress path s := by
    cases path
    · change ptr ret 22 + 64 = ptr s 22 + 64
      rw [kept 22 (by decide) (by decide)]
    · change ret.mem.read64 (ret.sp+64) = s.mem.read64 (s.sp+64)
      rw [stack, mem]
      apply chunkStable
      · unfold apart
        intro i hi j hj overlap
        bv_omega
      · unfold apart
        intro i hi j hj overlap
        bv_omega
  have loadedOrigin : ret.mem.read64 (originAddress path ret) = s.mem.read64 (originAddress path s) := by
    rw [originSame, mem]
    exact chunkStable s _ entry.originInput entry.originOutput
  have period := resultWord s ret stack mem status
  have resultRead : ptr ret 0 = 0 → ret.mem.canRead (ret.sp+56) 8 = true := by
    intro _
    rw [stack, mem]
    exact chunkRead s _ _ entry.resultReadable
  have clockRead : path = .antiDeadlock → ret.mem.canRead (ret.sp+64) 8 = true := by
    intro h
    rw [stack, mem]
    exact chunkRead s _ _ (entry.clockReadable h)
  have readOrigin : ret.mem.canRead (originAddress path ret) 8 = true := by
    rw [originSame, mem]
    exact chunkRead s _ _ entry.originReadable
  obtain ⟨t, after, endPC, endRunning, endSP, endMem, result, _, maintained⟩ :=
    probe_deadline_equal path base ret image running pc aligned resultRead clockRead readOrigin
  rw [loadedOrigin, period] at after result
  refine ⟨start, ret, t, call, payload, leaf, after, endPC, endRunning,
    endSP.trans stack, endMem.trans mem, result, ?_, bound, conn, idx, dest, stack, status, originSame⟩
  intro reg high lr
  have notZero : reg ≠ 0#5 := by intro h; subst reg; contradiction
  have notNine : reg ≠ 9#5 := by intro h; subst reg; contradiction
  exact (maintained reg notZero notNine).trans (kept reg (by omega) lr)

theorem probe_call_equal : ProbeCallExpected := by
  intro path base s entry
  obtain ⟨start, ret, t, call, input, leaf, cont, pc, alive, sp, mem, due, keep, bound, _⟩ :=
    probe_access_equal path base s entry
  exact ⟨start, ret, t, call, input, leaf, cont, pc, alive, sp, mem, due, keep, bound⟩

end Quic.SetLossTimer.RFC9002.ARM64
