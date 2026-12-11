import Proofs.QuicDetectLossARM64Congestion
import Proofs.QuicPersistentCongestionARM64Execution

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

private abbrev addr := instructionAddress
private abbrev leafEntry (base : Word) := addr base 140 + 1376

private theorem persistent_fetches (base : Word) (s t : State)
    {trace : List Quic.CCLost.TraceEvent}
    (run : Quic.PersistentCongestion.ARM64.Fetched
      (Quic.PersistentCongestion.ARM64.program (leafEntry base)) s trace t) :
    ∃ events, Fetched (program base) s events t ∧
      (events.filter (fun e => match e with | .fetch .. => true | _ => false)).length = trace.length := by
  induction run with
  | done s => exact ⟨[], .done s, rfl⟩
  | next live fetch _ ih =>
    obtain ⟨events, suffix, count⟩ := ih
    exact ⟨_, .next live fetch suffix, by simp [observe, List.filter_append, count]; split <;> simp <;> omega⟩

/-- Memory ownership at the scan's persistent-congestion gate. -/
structure PersistentOwned (base : Word) (s : State) : Prop where
  leafImage : Quic.PersistentCongestion.ARM64.HasImage (leafEntry base) s.mem
  leafExtent : (Quic.Baseline.Region.mk (leafEntry base) 108).Valid
  connection : Quic.CCLost.AlignedExtent (value s 19#5) Quic.CCLost.connectionSize
  stackExtent : (Quic.Baseline.Region.mk s.sp 176).Valid
  stackAligned : s.sp.toNat % 16 = 0
  separateCode : Separated (value s 19#5) Quic.CCLost.connectionSize (leafEntry base) 108
  separateStack : Separated (value s 19#5) Quic.CCLost.connectionSize s.sp 176
  readLatest : s.mem.canRead (value s 19#5 + 0x8d0) 8 = true
  readSmooth : s.mem.canRead (value s 19#5 + 0x8e0) 8 = true
  readVariance : s.mem.canRead (value s 19#5 + 0x8e8) 8 = true
  readDelay : s.mem.canRead (value s 19#5 + 0x830) 8 = true
  writeWindow : s.mem.canWrite (value s 19#5 + 0x8b8) 8 = true
  writeRecovery : s.mem.canWrite (value s 19#5 + 0x8c8) 8 = true
  writeMinimum : s.mem.canWrite (value s 19#5 + 0x8d8) 8 = true

private theorem persistent_ready (base : Word) (s a : State)
    (image : HasImage base s.mem) (owned : PersistentOwned base s)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (pc : a.pc = leafEntry base) (mem : a.mem = s.mem) (sp : a.sp = s.sp)
    (live : a.status = .Running) (conn : value a 0#5 = value s 19#5)
    (span : value a 1#5 = s.sp + 160) (lr : value a 30#5 = addr base 141) :
    Quic.PersistentCongestion.ARM64.Entry (leafEntry base) a := by
  have span' : Quic.PersistentCongestion.ARM64.spanPtr a = s.sp + 160 := span
  have conn' : Quic.PersistentCongestion.ARM64.conn a = value s 19#5 := conn
  have lr' : a.readReg64 (.gpr 30) = addr base 141 := lr
  have frame : s.sp.toNat + 176 ≤ 2^64 := owned.stackExtent
  have spanNat : (s.sp + 160).toNat = s.sp.toNat + 160 := by
    rw [BitVec.toNat_add]
    change (s.sp.toNat + 160) % 2^64 = s.sp.toNat + 160
    exact Nat.mod_eq_of_lt (by omega)
  have spanExtent : Quic.CCLost.AlignedExtent (s.sp + 160) 8 := by
    refine ⟨?_, ?_⟩
    · rw [spanNat]
      have stack := owned.stackAligned
      omega
    · change (s.sp + 160).toNat + 8 ≤ 2^64
      rw [spanNat]
      omega
  refine ⟨mem.symm ▸ owned.leafImage, pc, live, sp ▸ owned.stackAligned,
    ?_, owned.leafExtent, conn' ▸ owned.connection, span' ▸ spanExtent,
    conn' ▸ owned.separateCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lr']
    exact (image ⟨141, by decide⟩).1
  · rw [conn', span']
    intro i hi j hj
    rw [BitVec.add_assoc]
    change value s 19#5 + BitVec.ofNat 64 i ≠ s.sp + (BitVec.ofNat 64 160 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact owned.separateStack i hi _ (by omega)
  · rw [mem, span']; exact readSpan
  · rw [mem, conn']; exact owned.readLatest
  · rw [mem, conn']; exact owned.readSmooth
  · rw [mem, conn']; exact owned.readVariance
  · rw [mem, conn']; exact owned.readDelay
  · rw [mem, conn']; exact owned.writeWindow
  · rw [mem, conn']; exact owned.writeRecovery
  · rw [mem, conn']; exact owned.writeMinimum

/-- Compose the detector's nonzero-span dispatch with the independently
checked persistent-congestion leaf. The reference memory uses the exact
read-only span passed by the scanner. -/
theorem persistent_congestion_linked (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 136) (aligned : s.spAligned = true)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (nonzero : s.mem.read64 (s.sp + 160) ≠ 0#64)
    (owned : PersistentOwned base s) :
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 141 ∧ t.sp = s.sp ∧ t.status = .Running ∧ value t 0#5 = 0 ∧
      t.mem = (if 3 * ((s.mem.read64 (value s 19#5 + 0x8e0)).toNat +
        max (4 * (s.mem.read64 (value s 19#5 + 0x8e8)).toNat) 1000 +
        (s.mem.read64 (value s 19#5 + 0x830)).toNat) < (s.mem.read64 (s.sp + 160)).toNat then
          ((s.mem.write64 (value s 19#5 + 0x8b8) 2400).write64
            (value s 19#5 + 0x8c8) 0).write64 (value s 19#5 + 0x8d8)
            (s.mem.read64 (value s 19#5 + 0x8d0))
        else s.mem) ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 9#5 →
        r ≠ 30#5 → value t r = value s r := by
  obtain ⟨a, setup, aPC, aMem, aSP, aLive, aConn, aSpan, aLR, aRegs⟩ :=
    persistent_congestion_call base s image running pc aligned readSpan nonzero
  have ready := persistent_ready base s a image owned readSpan aPC aMem aSP aLive aConn aSpan aLR
  obtain ⟨t, trace, execute, memory, abi, bound⟩ :=
    Quic.PersistentCongestion.ARM64.executes (leafEntry base) a ready
  obtain ⟨ret, live, status, saved, ambient⟩ := abi
  obtain ⟨events, run, count⟩ := persistent_fetches base a t execute
  have conn : Quic.PersistentCongestion.ARM64.conn a = value s 19#5 := aConn
  have span : Quic.PersistentCongestion.ARM64.spanPtr a = s.sp + 160 := aSpan
  have step := fetchedAppend base s a t _ _ setup run
  have ret' : t.pc = addr base 141 := ret.trans aLR
  have stack : t.sp = s.sp := (congrArg State.sp ambient).trans aSP
  refine ⟨t, _, step, ret', stack, live, status, ?_, ?_⟩
  · rw [memory]
    simp only [Quic.PersistentCongestion.ARM64.referenceMemory, Quic.PersistentCongestion.ARM64.before,
      Quic.PersistentCongestion.RecoveryState.duration, conn, aMem, span]
  · intro r h0 h1 h2 h3 h9 h30
    have regs : t.regs.read r = a.regs.read r := saved r h0 h2 h3
    exact (show value t r = value a r by simp only [value, State.readReg64, regs]).trans (aRegs r h0 h1 h9 h30)

/-- The persistent-congestion gate either skips a zero span or calls the
checked recovery leaf and returns its exact three-word effect. -/
theorem persistent_congestion_stage (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 136) (aligned : s.spAligned = true)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (owned : s.mem.read64 (s.sp + 160) ≠ 0#64 → PersistentOwned base s) :
    let span := (s.mem.read64 (s.sp + 160)).toNat
    let conn := value s 19#5
    let duration := 3 * ((s.mem.read64 (conn + 0x8e0)).toNat +
      max (4 * (s.mem.read64 (conn + 0x8e8)).toNat) 1000 +
      (s.mem.read64 (conn + 0x830)).toNat)
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 141 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = (if duration < span then ((s.mem.write64 (conn + 0x8b8) 2400).write64
        (conn + 0x8c8) 0).write64 (conn + 0x8d8) (s.mem.read64 (conn + 0x8d0)) else s.mem) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → value t r = value s r := by
  by_cases zero : s.mem.read64 (s.sp + 160) = 0#64
  · obtain skip := no_persistent_gate base s image running pc aligned readSpan zero
    refine ⟨_, _, skip, rfl, rfl, running, ?_, ?_⟩
    · rw [zero]
      have absurd (n : Nat) : ¬ n < (0#64).toNat := Nat.not_lt_zero n
      rw [if_neg (absurd _)]
      rfl
    · intro r lo hi
      have other : r ≠ 9#5 := by intro eq; subst r; revert lo; decide
      change value (set s 9 0) r = value s r
      simp [set, value, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, other]
  · obtain ⟨t, events, execute, next, sp, live, _, mem, preserve⟩ :=
      persistent_congestion_linked base s image running pc aligned readSpan zero (owned zero)
    refine ⟨t, events, execute, next, sp, live, mem, ?_⟩
    intro r lo hi
    apply preserve
    all_goals intro eq; subst r; revert lo hi; decide

end Quic.DetectLoss.ARM64
