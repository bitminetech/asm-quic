import Proofs.QuicDetectLossARM64Congestion
import Proofs.QuicCCLostARM64

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private abbrev addr := instructionAddress
private abbrev leafEntry (base : Word) := addr base 135 + 212

private theorem congestion_fetches (base : Word) (s t : State)
    {trace : List Quic.CCLost.TraceEvent}
    (run : Quic.CCLost.ARM64.Fetched (Quic.CCLost.ARM64.program (leafEntry base)) s trace t) :
    ∃ events, Fetched (program base) s events t ∧
      (events.filter (fun e => match e with | .fetch .. => true | _ => false)).length = trace.length := by
  induction run with
  | done s => exact ⟨[], .done s, rfl⟩
  | next live fetch _ ih =>
    obtain ⟨events, suffix, count⟩ := ih
    exact ⟨_, .next live fetch suffix, by simp [observe, List.filter_append, count]; split <;> simp <;> omega⟩

/-- Owned caller regions for the linked NewReno loss handler. -/
structure NewRenoOwned (base : Word) (s : State) : Prop where
  leafImage : Quic.CCLost.ARM64.HasImage (leafEntry base) s.mem
  leafExtent : (Quic.Baseline.Region.mk (leafEntry base) 64).Valid
  leafFrame : Separated (leafEntry base) 64 s.sp 176
  connection : Quic.CCLost.AlignedExtent (value s 19#5) Quic.CCLost.connectionSize
  stackExtent : (Quic.Baseline.Region.mk s.sp 176).Valid
  stackAligned : s.sp.toNat % 16 = 0
  clock : Quic.CCLost.AlignedExtent (value s 27#5 + 208) 8
  separateCode : Separated (value s 19#5) Quic.CCLost.connectionSize (leafEntry base) 64
  separateStack : Separated (value s 19#5) Quic.CCLost.connectionSize s.sp 176
  separateClock : Separated (value s 19#5) Quic.CCLost.connectionSize (value s 27#5 + 208) 8
  readSent : s.mem.canRead (s.sp + 96) 8 = true
  readNow : s.mem.canRead (value s 27#5 + 208) 8 = true
  readRecovery : s.mem.canRead (value s 19#5 + 0x8c8) 8 = true
  readWindow : s.mem.canRead (value s 19#5 + 0x8b8) 8 = true
  writeRecovery : s.mem.canWrite (value s 19#5 + 0x8c8) 8 = true
  writeThreshold : s.mem.canWrite (value s 19#5 + 0x8c0) 8 = true
  writeWindow : s.mem.canWrite (value s 19#5 + 0x8b8) 8 = true

private theorem congestion_ready (base : Word) (s a : State)
    (image : HasImage base s.mem) (owned : NewRenoOwned base s)
    (pc : a.pc = leafEntry base)
    (mem : a.mem = s.mem.write64 (s.sp + 96) (value s 26#5)) (sp : a.sp = s.sp)
    (live : a.status = .Running) (conn : value a 0#5 = value s 19#5)
    (sent : value a 1#5 = s.sp + 96) (now : value a 2#5 = value s 27#5 + 208)
    (lr : value a 30#5 = addr base 136) :
    Quic.CCLost.ARM64.Entry (leafEntry base) a := by
  have conn' : Quic.CCLost.ARM64.conn a = value s 19#5 := conn
  have sent' : Quic.CCLost.ARM64.sentPtr a = s.sp + 96 := sent
  have now' : Quic.CCLost.ARM64.nowPtr a = value s 27#5 + 208 := now
  have lr' : a.readReg64 (.gpr 30) = addr base 136 := lr
  have bound : s.sp.toNat + 176 ≤ 2^64 := owned.stackExtent
  have sentNat : (s.sp + 96).toNat = s.sp.toNat + 96 := by
    rw [BitVec.toNat_add]
    change (s.sp.toNat + 96) % 2^64 = s.sp.toNat + 96
    exact Nat.mod_eq_of_lt (by omega)
  have sentExtent : Quic.CCLost.AlignedExtent (s.sp + 96) 8 := by
    refine ⟨?_, ?_⟩
    · rw [sentNat]
      have stack := owned.stackAligned
      omega
    · change (s.sp + 96).toNat + 8 ≤ 2^64
      rw [sentNat]
      omega
  have aImage : Quic.CCLost.ARM64.HasImage (leafEntry base) a.mem := by
    rw [mem]
    apply Quic.CCLost.ARM64.stableImage _ _ _ _ owned.leafImage
    intro i hi j hj
    rw [BitVec.add_assoc s.sp]
    change leafEntry base + BitVec.ofNat 64 i ≠ s.sp + (BitVec.ofNat 64 96 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact owned.leafFrame i hi _ (by omega)
  have reads (pointer : Word) (grant : s.mem.canRead pointer 8 = true) :
      a.mem.canRead pointer 8 = true := by rw [mem]; exact write64_canRead _ _ _ _ _ grant
  refine ⟨aImage, pc, live, sp ▸ owned.stackAligned, ?_, owned.leafExtent, conn' ▸ owned.connection,
    sent' ▸ sentExtent, now' ▸ owned.clock, conn' ▸ owned.separateCode, ?_,
    conn' ▸ now' ▸ owned.separateClock, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lr']
    exact (image ⟨136, by decide⟩).1
  · rw [conn', sent']
    intro i hi j hj
    rw [BitVec.add_assoc]
    change value s 19#5 + BitVec.ofNat 64 i ≠ s.sp + (BitVec.ofNat 64 96 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact owned.separateStack i hi _ (by omega)
  · rw [sent']; exact reads _ owned.readSent
  · rw [now']; exact reads _ owned.readNow
  · rw [conn']; exact reads _ owned.readRecovery
  · rw [conn']; exact reads _ owned.readWindow
  · rw [conn', mem, write64_canWrite]; exact owned.writeRecovery
  · rw [conn', mem, write64_canWrite]; exact owned.writeThreshold
  · rw [conn', mem, write64_canWrite]; exact owned.writeWindow

/-- The nonzero NewReno branch and checked loss leaf execute together and
return to the detector's persistent-congestion gate. -/
theorem congestion_loss_linked (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 130) (aligned : s.spAligned = true)
    (writeTime : s.mem.canWrite (s.sp + 96) 8 = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (nonzero : value s 26#5 ≠ 0#64)
    (owned : NewRenoOwned base s)
    (clockStack : Separated (value s 27#5 + 208) 8 s.sp 176) :
    let conn := value s 19#5
    let sent := value s 26#5
    let now := s.mem.read64 (value s 27#5 + 208)
    let old := Quic.CCLost.snapshot s.mem.read64 conn
    let m := s.mem.write64 (s.sp + 96) sent
    let result := Quic.CCLost.transition old sent now
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 136 ∧ t.sp = s.sp ∧ t.status = .Running ∧ value t 0#5 = 0 ∧
      t.mem = (if Quic.CCLost.newEpoch old sent then
        ((m.write64 (conn + 0x8c8) result.recovery).write64 (conn + 0x8c0) result.threshold).write64
          (conn + 0x8b8) result.window else m) ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 30#5 →
        value t r = value s r := by
  obtain ⟨a, setup, aPC, aMem, aSP, aLive, _, aConn, aSent, aNow, aLR, aRegs⟩ :=
    congestion_loss_call base s image running pc aligned writeTime frame nonzero
  have ready := congestion_ready base s a image owned aPC aMem aSP aLive aConn aSent aNow aLR
  obtain ⟨t, execute, memory, abi, _⟩ := Quic.CCLost.ARM64.contract (leafEntry base) a ready
  obtain ⟨ret, stack, live, status, saved, _⟩ := abi
  obtain ⟨events, run, _⟩ := congestion_fetches base a t execute
  have conn : Quic.CCLost.ARM64.conn a = value s 19#5 := aConn
  have readInitial (p : Word) (apart : Separated p 8 s.sp 176) :
      a.mem.read64 p = s.mem.read64 p := by
    rw [aMem]
    apply (wordStable s.mem _ _ _ ?_).2.2
    intro i hi j hj
    rw [BitVec.add_assoc]
    change p + BitVec.ofNat 64 i ≠ s.sp + (BitVec.ofNat 64 96 + BitVec.ofNat 64 j)
    rw [← BitVec.ofNat_add]
    exact apart _ hi _ (by omega)
  have preservedField (off : Nat) (fit : off + 8 ≤ Quic.CCLost.connectionSize) :
      a.mem.read64 (value s 19#5 + BitVec.ofNat 64 off) =
        s.mem.read64 (value s 19#5 + BitVec.ofNat 64 off) := by
    apply readInitial
    intro i hi j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact owned.separateStack _ (by omega) _ hj
  have previous : Quic.CCLost.ARM64.before a = Quic.CCLost.snapshot s.mem.read64 (value s 19#5) := by
    simp only [Quic.CCLost.ARM64.before, conn, Quic.CCLost.snapshot]
    have recover : a.mem.read64 (value s 19#5 + Quic.CCLost.recoveryOffset) =
        s.mem.read64 (value s 19#5 + Quic.CCLost.recoveryOffset) := preservedField 0x8c8 (by decide)
    have window : a.mem.read64 (value s 19#5 + Quic.CCLost.windowOffset) =
        s.mem.read64 (value s 19#5 + Quic.CCLost.windowOffset) := preservedField 0x8b8 (by decide)
    have threshold : a.mem.read64 (value s 19#5 + Quic.CCLost.thresholdOffset) =
        s.mem.read64 (value s 19#5 + Quic.CCLost.thresholdOffset) := preservedField 0x8c0 (by decide)
    rw [recover, window, threshold]
  have sent : Quic.CCLost.ARM64.sent a = value s 26#5 := by
    change a.mem.read64 (value a 1#5) = _
    rw [aSent, aMem, word_roundtrip]
  have now : Quic.CCLost.ARM64.now a = s.mem.read64 (value s 27#5 + 208) := by
    change a.mem.read64 (value a 2#5) = _
    rw [aNow]
    exact readInitial _ clockStack
  have whole := fetchedAppend base s a t _ _ setup run
  refine ⟨t, _, whole, ret.trans aLR, stack.trans aSP, live, status, ?_, ?_⟩
  · rw [memory]
    simp only [Quic.CCLost.ARM64.referenceMemory, previous, sent, now, conn, aMem,
      Quic.CCLost.recoveryOffset, Quic.CCLost.windowOffset, Quic.CCLost.thresholdOffset]
  · intro r h0 h1 h2 h3 h4 h30
    have regs : t.regs.read r = a.regs.read r := saved r h0 h3 h4
    exact (show value t r = value a r by simp only [value, State.readReg64, regs]).trans (aRegs r h0 h1 h2 h30)

/-- NewReno dispatch for either scan summary. A zero timestamp performs
no store and passes control directly to the persistent gate. -/
theorem newreno_stage (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 130) (aligned : s.spAligned = true)
    (writeTime : s.mem.canWrite (s.sp + 96) 8 = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (owned : value s 26#5 ≠ 0#64 → NewRenoOwned base s)
    (clockStack : Separated (value s 27#5 + 208) 8 s.sp 176) :
    let conn := value s 19#5
    let sent := value s 26#5
    let now := s.mem.read64 (value s 27#5 + 208)
    let old := Quic.CCLost.snapshot s.mem.read64 conn
    let m := if sent = 0#64 then s.mem else s.mem.write64 (s.sp + 96) sent
    let result := Quic.CCLost.transition old sent now
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 136 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.mem = (if Quic.CCLost.newEpoch old sent then
        ((m.write64 (conn + 0x8c8) result.recovery).write64 (conn + 0x8c0) result.threshold).write64
          (conn + 0x8b8) result.window else m) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → value t r = value s r := by
  by_cases zero : value s 26#5 = 0#64
  · have skip := no_newreno_gate base s image running pc zero
    refine ⟨_, _, skip, rfl, rfl, running, ?_, fun _ _ _ => rfl⟩
    rw [if_pos zero, zero]
    have absent (old : Quic.CCLost.CongestionState) : ¬ Quic.CCLost.newEpoch old 0#64 := by
      unfold Quic.CCLost.newEpoch
      exact Nat.not_lt_zero _
    rw [if_neg (absent _)]
    rfl
  · obtain ⟨t, events, run, next, sp, live, _, mem, regs⟩ :=
      congestion_loss_linked base s image running pc aligned writeTime frame zero (owned zero) clockStack
    refine ⟨t, events, run, next, sp, live, ?_, ?_⟩
    · rw [if_neg zero]
      exact mem
    · intro r lo hi
      apply regs
      all_goals intro eq; subst r; revert lo hi; decide

end Quic.DetectLoss.ARM64
