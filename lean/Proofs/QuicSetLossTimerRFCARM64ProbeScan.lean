import Expected.QuicSetLossTimerRFCARM64ProbeScanSchedule
import Proofs.QuicSetLossTimerRFCARM64ProbeIteration
import Proofs.QuicSetLossTimerArithmetic

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (stableImage subApart write64_canRead write64_canWrite write64_readOutside)

set_option maxRecDepth 6000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem scratchRead {sp p : Word} {m n : Memory} (scratch : ProbeScratch sp m n)
    (a : apart p 8 (sp+48) 8) (b : apart p 8 (sp+56) 8) : n.read64 p = m.read64 p := by
  induction scratch with
  | same => rfl
  | index _ _ ih => exact (write64_readOutside _ _ _ _ a).trans ih
  | result _ _ ih => exact (write64_readOutside _ _ _ _ b).trans ih

theorem scratchCanRead {sp p : Word} {m n : Memory} (scratch : ProbeScratch sp m n)
    (allowed : m.canRead p 8 = true) : n.canRead p 8 = true := by
  induction scratch with
  | same => exact allowed
  | index _ _ ih => exact write64_canRead _ _ _ _ _ ih
  | result _ _ ih => exact write64_canRead _ _ _ _ _ ih

theorem scratchCanWrite {sp p : Word} {m n : Memory} (scratch : ProbeScratch sp m n)
    (allowed : m.canWrite p 8 = true) : n.canWrite p 8 = true := by
  induction scratch with
  | same => exact allowed
  | index _ _ ih => rwa [write64_canWrite]
  | result _ _ ih => rwa [write64_canWrite]

theorem scratchImage {sp base : Word} {m n : Memory} {words : List (BitVec 32)}
    (scratch : ProbeScratch sp m n)
    (code : ∀ i : Fin words.length, let a := addr base i; a.toNat % 4 = 0 ∧
      m.canExec a 4 = true ∧ m.read32 a = words[i.val])
    (a : apart base (4 * words.length) (sp+48) 8)
    (b : apart base (4 * words.length) (sp+56) 8) :
    ∀ i : Fin words.length, let a := addr base i; a.toNat % 4 = 0 ∧
      n.canExec a 4 = true ∧ n.read32 a = words[i.val] := by
  induction scratch with
  | same => exact code
  | index _ _ ih => exact stableImage ih a
  | result _ _ ih => exact stableImage ih b

private theorem scratchStep (s u : State) (sp : u.sp = s.sp) (mem : ProbeScratch s.sp s.mem u.mem) :
    ProbeScratch s.sp s.mem (probeIterationMemory u) := by
  have lookup : ProbeScratch s.sp s.mem (lookupMemory u) := by
    unfold lookupMemory
    rw [sp]
    exact .result (.index mem _) _
  unfold probeIterationMemory
  split
  · have prepared : ProbeScratch s.sp s.mem ((lookupMemory u).write64 (u.sp+48) (ptr u 20)) := by
      rw [sp]
      exact .index lookup _
    split
    · exact prepared
    · rename_i value equation
      change ProbeScratch s.sp s.mem (((lookupMemory u).write64 (u.sp+48) (ptr u 20)).write64 (u.sp+56) value)
      have out : u.sp + 56 = s.sp + 56 := congrArg (fun p : Word => p+56) sp
      rw [out]
      exact ProbeScratch.result prepared value
  · exact lookup

private theorem physicalRead (s : State) {m : Memory} (scratch : ProbeScratch s.sp s.mem m)
    (off : Word) (inside : off.toNat + 8 ≤ connectionSize)
    (sep : apart (ptr s 19) connectionSize s.sp 80) :
    m.read64 (ptr s 19 + off) = s.mem.read64 (ptr s 19 + off) := by
  apply scratchRead scratch
  · simpa only [BitVec.ofNat_toNat] using subApart sep (i := off.toNat) (j := 48) (n := 8) inside (by decide)
  · simpa only [BitVec.ofNat_toNat] using subApart sep (i := off.toNat) (j := 56) (n := 8) inside (by decide)

private theorem spaceOffset (space : Space) : Quic.Space.Registered.result space.id =
    BitVec.ofNat 64 (Quic.Space.offset space.layout) := by cases space <;> decide +kernel

private theorem countValid (space : Space) : Quic.Space.Registered.validIndex space.id := by
  unfold Quic.Space.Registered.validIndex
  cases space <;> decide +kernel

theorem flagsConfirmed (flags : Word) :
    flags &&& 8#64 = 0#64 ↔ flags.getLsbD 3 = false := by
  have mask (i : Nat) (hi : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [show 8#64 = BitVec.ofNat 64 (2^3) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp [hi]
  constructor
  · intro h
    have bit := congrArg (fun w : Word => w.getLsbD 3) h
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask 3 (by decide), decide_true,
      Bool.and_true] using bit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases e : 3 = i
    · subst i; simpa only [decide_true, Bool.and_true] using h
    · simp [e]

theorem deadline_period_uncapped (r : Recovery) (space : Space) (origin : Word) :
    probeDeadline r space origin = deadline origin
      ((Quic.PTOPeriodUncapped.period space.id r.smooth r.variance r.delay r.backoff).2.getD unset).toNat := by
  have valid : space.id.toNat ≤ 2 := by cases space <;> decide
  have dur : duration r space = Quic.PTOPeriodUncapped.duration space.id r.smooth
      r.variance r.delay r.backoff := by cases space <;> rfl
  unfold probeDeadline Quic.PTOPeriodUncapped.period
  rw [← dur]
  simp only [valid, true_and]
  split
  · rename_i fits
    simp only [Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  · rename_i over
    have lm : latest.toNat = 18446744073709551614 := by decide
    have um : unset.toNat = 18446744073709551615 := by decide
    unfold deadline
    rw [Option.getD_none, lm, um, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

private theorem probeOne (base : Word) (s u : State) (space : Space) (entry : ProbeScanEntry base s)
    (scratch : ProbeScratch s.sp s.mem u.mem) (conn : ptr u 19 = ptr s 19)
    (stack : u.sp = s.sp) (counter : ptr u 20 = space.id) (pc : u.pc = addr base 41)
    (alive : u.status = .Running) :
    let trace := publicProbeSpace base s.sp (ptr s 19) (s.mem.read64 (ptr s 19 + flagsOffset))
      (recovery s.mem.read64 (ptr s 19) 0) space
    ∃ t, LinkedFetched base u trace t ∧ trace.length ≤ 71 ∧
      t.pc = addr base (if space.id.toNat < 2 then 41 else 77) ∧ t.status = .Running ∧
      t.sp = s.sp ∧ ptr t 19 = ptr s 19 ∧ ptr t 20 = space.id + 1 ∧
      ptr t 21 = earlier (probeState s space) (ptr u 21) ∧ ProbeScratch s.sp s.mem t.mem ∧
      ptr t 22 = Quic.SetLossTimer.spaceBase (ptr s 19) space := by
  have readAt : probeSpace u = Quic.SetLossTimer.spaceBase (ptr s 19) space := by
    unfold probeSpace Quic.SetLossTimer.spaceBase
    rw [conn, counter, spaceOffset]
  have read (p : Word) (h : s.mem.canRead p 8 = true) : u.mem.canRead p 8 = true :=
    scratchCanRead scratch h
  have write (p : Word) (h : s.mem.canWrite p 8 = true) : u.mem.canWrite p 8 = true :=
    scratchCanWrite scratch h
  have e : ProbeIterationEntry base u := by
    refine ⟨⟨scratchImage scratch entry.timerImage entry.indexTimerCode entry.outputTimerCode,
      scratchImage scratch entry.calleeImage entry.indexSpaceCode entry.outputSpaceCode,
      pc, alive, counter ▸ countValid space, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      scratchImage scratch entry.periodImage entry.indexPeriodCode entry.outputPeriodCode,
      conn ▸ entry.connExtent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stack]; exact entry.stackAligned
    · rw [stack]; exact read _ entry.indexReadable
    · rw [stack]; exact write _ entry.indexWritable
    · rw [stack]; exact write _ entry.outputWritable
    · rw [stack]; exact entry.indexTimerCode
    · rw [stack]; exact entry.indexSpaceCode
    · rw [stack]; exact entry.outputSpaceCode
    · rw [stack]; exact entry.inputExtent
    · rw [stack]; exact entry.outputExtent
    · rw [conn, stack]; exact entry.connStack
    · rw [stack]; exact entry.outputTimerCode
    · rw [stack]; exact entry.indexPeriodCode
    · rw [stack]; exact entry.outputPeriodCode
    · rw [stack]; exact read _ entry.outputReadable
    · rw [readAt]; exact read _ (entry.spaceFlightRead space)
    · rw [conn]; exact read _ entry.flagsReadable
    · rw [readAt]; exact read _ (entry.spaceSentRead space)
    · intro off h
      rw [conn]
      exact read _ (entry.inputWordsReadable off h)
  have field (off : Word) (limit : off.toNat + 8 ≤ connectionSize) :
      u.mem.read64 (ptr s 19 + off) = s.mem.read64 (ptr s 19 + off) :=
    physicalRead s scratch off limit entry.connStack
  have packetRead (offset : Word) (h : offset = spaceFlightOffset ∨ offset = spaceSentOffset) :
      u.mem.read64 (Quic.SetLossTimer.spaceBase (ptr s 19) space + offset) =
        s.mem.read64 (Quic.SetLossTimer.spaceBase (ptr s 19) space + offset) := by
    unfold Quic.SetLossTimer.spaceBase
    rw [BitVec.add_assoc]
    apply field
    rcases h with rfl | rfl <;> cases space <;> decide +kernel
  let r := recovery s.mem.read64 (ptr s 19) 0
  have inputs : probeWord u = ⟨space.id, r.smooth, r.variance, r.delay, r.backoff⟩ := by
    unfold probeWord
    dsimp only
    rw [conn, counter, field smoothOffset (by decide), field varianceOffset (by decide),
      field delayOffset (by decide), field countOffset (by decide)]
    rfl
  have origin : u.mem.read64 (probeSpace u + spaceSentOffset) = (r.space space).lastSent := by
    rw [readAt, packetRead _ (Or.inr rfl)]
    rfl
  have eligibility : probeCanRun u ↔ ¬((r.space space).inFlight = 0 ∨
      (space = .application ∧ r.confirmed = false)) := by
    unfold probeCanRun
    rw [readAt, packetRead _ (Or.inl rfl), conn, counter, field flagsOffset (by decide)]
    cases space <;>
      simp [r, recovery, Space.id, Recovery.confirmed, flagsConfirmed]
  have folded : probeIterationCandidate u = earlier (probeState s space) (ptr u 21) := by
    unfold probeIterationCandidate probeState flightDeadline
    change (if probeCanRun u then _ else _) =
      earlier (if (r.space space).inFlight = 0 ∨ (space = .application ∧ r.confirmed = false)
        then unset else probeDeadline r space (r.space space).lastSent) (ptr u 21)
    by_cases skip : (r.space space).inFlight = 0 ∨ (space = .application ∧ r.confirmed = false)
    · rw [if_pos skip, if_neg (fun h => (eligibility.mp h) skip)]
      unfold earlier
      have w := (ptr u 21).isLt
      have max : unset.toNat = 2^64-1 := by decide
      rw [if_neg (by omega)]
    · rw [if_neg skip, if_pos (eligibility.mpr skip), origin, inputs, deadline_period_uncapped]
      rfl
  obtain ⟨t, ran, bound, dest, live, tsp, tconn, tcount, min, mem, packet⟩ :=
    probe_iteration_schedule_equal base u e
  have same : publicProbeIteration base u = publicProbeSpace base s.sp (ptr s 19)
      (s.mem.read64 (ptr s 19 + flagsOffset)) r space := by
    unfold publicProbeIteration publicProbeSpace
    dsimp only
    rw [inputs, origin, readAt, stack, conn, counter, field flagsOffset (by decide), packetRead _ (Or.inl rfl)]
    have flight : s.mem.read64 (Quic.SetLossTimer.spaceBase (ptr s 19) space + spaceFlightOffset) =
        (r.space space).inFlight := rfl
    rw [flight]
    by_cases skip : (r.space space).inFlight = 0 ∨ (space = .application ∧ r.confirmed = false)
    · rw [if_pos skip, if_neg (fun h => (eligibility.mp h) skip)]
    · rw [if_neg skip, if_pos (eligibility.mpr skip)]
  rw [same] at ran bound
  rw [counter] at dest tcount
  exact ⟨t, ran, bound, dest, live, tsp.trans stack, tconn.trans conn, tcount,
    min.trans folded, mem ▸ scratchStep s u stack scratch, packet.trans readAt⟩

private theorem earlierUnset (x : Word) : earlier x unset = x := by
  unfold earlier
  have max : unset.toNat = 2^64-1 := by decide
  have h := x.isLt
  by_cases less : x.toNat < unset.toNat
  · exact if_pos less
  · rw [if_neg less]
    apply BitVec.eq_of_toNat_eq
    omega

theorem probe_scan_schedule_equal : ProbeScanScheduleExpected := by
  intro base s entry
  obtain ⟨a, ran0, len0, pc0, status0, sp0, conn0, count0, min0, mem0, _⟩ :=
    probeOne base s s .initial entry (.same s.mem) rfl rfl entry.counter entry.pc entry.running
  obtain ⟨b, ran1, len1, pc1, status1, sp1, conn1, count1, min1, mem1, _⟩ :=
    probeOne base s a .handshake entry mem0 conn0 sp0 count0 pc0 status0
  obtain ⟨t, ran2, len2, pc2, status2, sp2, conn2, count2, min2, mem2, packet⟩ :=
    probeOne base s b .application entry mem1 conn1 sp1 count1 pc1 status1
  refine ⟨t, (ran0.append ran1).append ran2, ?_, pc2, status2,
    sp2, conn2, count2, ?_, mem2, packet⟩
  · simp only [publicProbeScan, List.length_append]
    omega
  · rw [min2, min1, min0, entry.candidate, earlierUnset]

theorem probe_scan_equal : ProbeScanExpected := by
  intro base s entry
  obtain ⟨t, run, rest⟩ := probe_scan_schedule_equal base s entry
  exact ⟨_, t, run, rest⟩

end Quic.SetLossTimer.RFC9002.ARM64
