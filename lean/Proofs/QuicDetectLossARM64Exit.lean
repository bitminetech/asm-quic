import Proofs.QuicDetectLossARM64Return
import Proofs.QuicDetectLossARM64RingInit

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private abbrev addr := instructionAddress

/-- Execute the two linked congestion gates when the scan produced neither
a newly lost in-flight send time nor a persistent congestion span. -/
theorem no_congestion_gates (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 130) (aligned : s.spAligned = true)
    (noFlight : value s 26#5 = 0#64)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (noSpan : s.mem.read64 (s.sp + 160) = 0#64) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 130) 4, .fetch (addr base 136) 4, .read (s.sp + 160) 8,
        .fetch (addr base 137) 4] t ∧
      t.pc = addr base 141 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → value t reg = value s reg := by
  let flightGate := Instr.cbz .W64 false (.gpr 26) 24
  let loadSpan := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 160)
  let spanGate := Instr.cbz .W64 false (.gpr 9) 16
  let a := s.setPC (addr base 136)
  let b := (set a 9 0).setPC (addr base 137)
  let t := b.setPC (addr base 141)
  have e0 : (program base).evalInst flightGate s = a := by
    simp [flightGate, Program.evalInst, execInstWithSvc,
      show s.readReg .W64 (.gpr 26#5) = 0#64 from noFlight,
      pc, a, addr, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst loadSpan a = b := by
    have stackLow : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
    change s.mem.canRead (s.sp + 160#64) 8 = true at readSpan
    change s.mem.read64 (s.sp + 160#64) = 0#64 at noSpan
    simp [loadSpan, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.spAligned, a, b, set, State.setPC,
      State.advancePC, State.readReg, State.readReg64, addr, instructionAddress,
      BitVec.add_assoc, stackLow, readSpan, noSpan, Memory.readSized, State.writeReg, State.writeReg64]
  have e2 : (program base).evalInst spanGate b = t := by
    simp [spanGate, Program.evalInst, execInstWithSvc, b, t, set, State.setPC,
      State.readReg, State.readReg64, State.writeReg64, State.writeReg, RegFile.write,
      RegFile.read, addr, instructionAddress, BitVec.add_assoc]
  have last := stepAt base b t t ⟨137, by decide⟩ spanGate image running rfl
    (by decide +kernel) e2 (.done t)
  have second := stepAt base a b t ⟨136, by decide⟩ loadSpan image running rfl
    (by decide +kernel) e1 last
  have run := stepAt base s a t ⟨130, by decide⟩ flightGate image running pc
    (by decide +kernel) e0 second
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_⟩
  · simpa only [observe, flightGate, loadSpan, spanGate, pc, show a.pc = addr base 136 from rfl,
      show b.pc = addr base 137 from rfl, show a.readReg64 .sp = s.sp from rfl] using run
  · intro reg neq
    simp [t, b, a, set, value, State.setPC, State.readReg64, State.writeReg64,
      RegFile.write, RegFile.read, neq]

/-- An empty sent ring bypasses all history loads and all congestion calls.
The only writes are the three span scratch words. -/
theorem empty_ring_return (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 41) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (writeEarliest : s.mem.canWrite (s.sp + 144) 8 = true)
    (writeLatest : s.mem.canWrite (s.sp + 152) 8 = true)
    (writeSpan : s.mem.canWrite (s.sp + 160) 8 = true)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (countReadable : s.mem.canRead (value s 19#5 + 2216) 8 = true)
    (countSeparate : Separated (value s 19#5 + 2216) 8 s.sp 176)
    (empty : s.mem.read64 (value s 19#5 + 2216) = 0#64)
    (frameReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset) 8 = true) :
    let m := ((s.mem.write64 (s.sp + 144) 0).write64 (s.sp + 152) 0).write64 (s.sp + 160) 0
    ∃ (t : State) (trace : List MachineEvent), Fetched (program base) s trace t ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.sp = s.sp + 176 ∧
      t.mem = m ∧ t.status = .Running ∧ value t 0#5 = 0 ∧
      value t 29#5 = s.mem.read64 s.sp ∧ value t 30#5 = s.mem.read64 (s.sp + 8) ∧
      ∀ reg : BitVec 5, 19 ≤ reg.toNat → reg.toNat ≤ 28 →
        value t reg = s.mem.read64 (s.sp + BitVec.ofNat 64 (16 + 8 * (reg.toNat - 19))) := by
  obtain ⟨a, init, aPC, aSP, aMem, aImage, aLive, _, _, maxLost, _⟩ :=
    start_ring_scan base s image running pc aligned frame writeEarliest writeLatest writeSpan
      countReadable countSeparate
  rw [if_pos empty] at aPC
  have grant (address : Word) (permitted : s.mem.canRead address 8 = true) :
      a.mem.canRead address 8 = true := by
    rw [aMem]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ permitted))
  have aSpanReadable : a.mem.canRead (a.sp + 160) 8 = true := by rw [aSP]; exact grant _ readSpan
  have aSpan : a.mem.read64 (a.sp + 160) = 0#64 := by rw [aSP, aMem, word_roundtrip]; rfl
  have aAligned : a.spAligned = true := by simpa only [State.spAligned, aSP] using aligned
  obtain ⟨b, gates, bPC, bMem, bSP, bLive, _⟩ :=
    no_congestion_gates base a aImage aLive aPC aAligned maxLost aSpanReadable aSpan
  have bImage : HasImage base b.mem := by rw [bMem]; exact aImage
  obtain ⟨c, okRun, cPC, cMem, cSP, cLive, ok, _⟩ := success_status base b bImage bLive bPC
  have stack := cSP.trans (bSP.trans aSP)
  have cImage : HasImage base c.mem := by rw [cMem]; exact bImage
  have cAligned : c.spAligned = true := by simpa only [State.spAligned, stack] using aligned
  have cReadable (offset : Nat) (multiple : offset % 8 = 0) (fit : offset + 8 ≤ 96) :
      c.mem.canRead (c.sp + BitVec.ofNat 64 offset) 8 = true := by
    rw [stack, cMem, bMem]
    exact grant _ (frameReadable offset multiple fit)
  obtain ⟨t, finish, ret, sp, mem, live, fp, lr, saved, regs⟩ :=
    detector_epilogue base c cImage cLive cPC cAligned cReadable
  rw [stack] at ret sp fp lr saved
  have keep (offset : Nat) (fit : offset + 8 ≤ 96) :
      c.mem.read64 (s.sp + BitVec.ofNat 64 offset) = s.mem.read64 (s.sp + BitVec.ofNat 64 offset) := by
    have apart (word : Nat) (lo : 144 ≤ word) (hi : word + 8 ≤ 176) :
        Separated (s.sp + BitVec.ofNat 64 offset) 8 (s.sp + BitVec.ofNat 64 word) 8 :=
      frameWordsSeparated s.sp offset word (by omega) hi (Or.inl (by omega))
    rw [cMem, bMem, aMem]
    have low := (wordStable s.mem (s.sp + 144) _ 0 (apart 144 (by decide) (by decide))).2.2
    have mid := (wordStable (s.mem.write64 (s.sp + 144) 0) (s.sp + 152) _ 0
      (apart 152 (by decide) (by decide))).2.2
    have high := (wordStable ((s.mem.write64 (s.sp + 144) 0).write64 (s.sp + 152) 0) (s.sp + 160) _ 0
      (apart 160 (by decide) (by decide))).2.2
    exact high.trans (mid.trans low)
  have keepFP : c.mem.read64 s.sp = s.mem.read64 s.sp := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using keep 0 (by decide)
  have keepLR : c.mem.read64 (s.sp + 8) = s.mem.read64 (s.sp + 8) := keep 8 (by decide)
  have whole := fetchedAppend base s a t _ _ init <| fetchedAppend base a b t _ _ gates <|
    fetchedAppend base b c t _ _ okRun finish
  refine ⟨t, _, whole, ret.trans keepLR, sp, mem.trans (cMem.trans (bMem.trans aMem)), live,
    (regs 0#5 (by decide)).trans ok, fp.trans keepFP, lr.trans keepLR, ?_⟩
  intro reg lo hi
  exact (saved reg lo hi).trans (keep _ (by omega))

/-- When the selected space has a largest ACK but the ring is empty,
the linked function resets the timer, computes the delay, and returns zero. -/
theorem ack_with_empty_ring_return (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 20) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) s.sp 176)
    (timerWritable : s.mem.canWrite (value s 0#5 + 56) 8 = true)
    (largestReadable : s.mem.canRead (value s 0#5 + 16) 8 = true)
    (timerCode : Separated base (4 * words.length) (value s 0#5 + 56) 8)
    (timerPrivate : Separated s.sp 176 (value s 0#5 + 56) 8)
    (present : s.mem.read64 (value s 0#5 + 16) ≠ unset)
    (latestRead : s.mem.canRead (value s 19#5 + 2256) 8 = true)
    (smoothRead : s.mem.canRead (value s 19#5 + 2272) 8 = true)
    (clockRead : s.mem.canRead (value s 27#5 + 208) 8 = true)
    (clockApart : Separated (value s 27#5 + 208) 8 (value s 0#5 + 56) 8)
    (finiteNow : (s.mem.read64 (value s 27#5 + 208)).toNat < timerNone)
    (writeEarliest : s.mem.canWrite (s.sp + 144) 8 = true)
    (writeLatest : s.mem.canWrite (s.sp + 152) 8 = true)
    (writeSpan : s.mem.canWrite (s.sp + 160) 8 = true)
    (readSpan : s.mem.canRead (s.sp + 160) 8 = true)
    (countReadable : s.mem.canRead (value s 19#5 + 2216) 8 = true)
    (countSeparate : Separated (value s 19#5 + 2216) 8 s.sp 176)
    (countTimer : Separated (value s 19#5 + 2216) 8 (value s 0#5 + 56) 8)
    (empty : s.mem.read64 (value s 19#5 + 2216) = 0#64)
    (frameReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset) 8 = true) :
    let m := (((s.mem.write64 (value s 0#5 + 56) unset).write64 (s.sp + 144) 0).write64
      (s.sp + 152) 0).write64 (s.sp + 160) 0
    ∃ (t : State) (trace : List MachineEvent), Fetched (program base) s trace t ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.sp = s.sp + 176 ∧
      t.mem = m ∧ t.status = .Running ∧ value t 0#5 = 0 ∧
      t.mem.read64 (value s 0#5 + 56) = unset ∧
      value t 29#5 = s.mem.read64 s.sp ∧ value t 30#5 = s.mem.read64 (s.sp + 8) ∧
      ∀ reg : BitVec 5, 19 ≤ reg.toNat → reg.toNat ≤ 28 →
        value t reg = s.mem.read64 (s.sp + BitVec.ofNat 64 (16 + 8 * (reg.toNat - 19))) := by
  let timerAddress := value s 0#5 + 56
  obtain ⟨a, reset, aPC, aMem, aImage, aSP, aLive, _, _, preserved⟩ :=
    reset_selected_timer base s image running pc timerWritable largestReadable timerCode
  rw [if_neg present] at aPC
  have aConn := preserved 19#5 (by decide) (by decide) (by decide)
  have aState := preserved 27#5 (by decide) (by decide) (by decide)
  have readAfter (address : Word) (allowed : s.mem.canRead address 8 = true) :
      a.mem.canRead address 8 = true := by
    rw [aMem]
    exact write64_canRead _ _ _ _ _ allowed
  have writeAfter (address : Word) (allowed : s.mem.canWrite address 8 = true) :
      a.mem.canWrite address 8 = true := by rw [aMem, write64_canWrite]; exact allowed
  have aLatest : a.mem.canRead (value a 19#5 + 2256) 8 = true := by
    rw [aConn]
    exact readAfter _ latestRead
  have aSmooth : a.mem.canRead (value a 19#5 + 2272) 8 = true := by
    rw [aConn]
    exact readAfter _ smoothRead
  have aClock : a.mem.canRead (value a 27#5 + 208) 8 = true := by
    rw [aState]
    exact readAfter _ clockRead
  have aFinite : (a.mem.read64 (value a 27#5 + 208)).toNat < timerNone := by
    rw [aState, aMem, (wordStable s.mem timerAddress _ unset clockApart).2.2]
    exact finiteNow
  obtain ⟨b, delay, bPC, bMem, bSP, bLive, _, _, bRegs⟩ :=
    delay_and_cutoff base a aImage aLive aPC aLatest aSmooth aClock aFinite
  have stack := bSP.trans aSP
  have bImage : HasImage base b.mem := by rw [bMem]; exact aImage
  have bConn := (bRegs 19#5 (by decide) (by decide) (by decide) (by decide)).trans aConn
  have bAligned : b.spAligned = true := by simpa only [State.spAligned, stack] using aligned
  have bFrame : Separated base (4 * words.length) b.sp 176 := by rw [stack]; exact frame
  have bWrite (offset : Word) (allowed : s.mem.canWrite (s.sp + offset) 8 = true) :
      b.mem.canWrite (b.sp + offset) 8 = true := by
    rw [stack, bMem]
    exact writeAfter _ allowed
  have bRead (address : Word) (allowed : s.mem.canRead address 8 = true) :
      b.mem.canRead address 8 = true := by rw [bMem]; exact readAfter _ allowed
  have bSpan : b.mem.canRead (b.sp + 160) 8 = true := by rw [stack]; exact bRead _ readSpan
  have bCount : b.mem.canRead (value b 19#5 + 2216) 8 = true := by
    rw [bConn]
    exact bRead _ countReadable
  have bSeparate : Separated (value b 19#5 + 2216) 8 b.sp 176 := by
    rw [bConn, stack]
    exact countSeparate
  have bEmpty : b.mem.read64 (value b 19#5 + 2216) = 0#64 := by
    rw [bConn, bMem, aMem]
    exact ((wordStable s.mem timerAddress _ unset countTimer).2.2).trans empty
  have bSaved (offset : Nat) (multiple : offset % 8 = 0) (fit : offset + 8 ≤ 96) :
      b.mem.canRead (b.sp + BitVec.ofNat 64 offset) 8 = true := by
    rw [stack]
    exact bRead _ (frameReadable offset multiple fit)
  obtain ⟨t, trace, scan, ret, sp, mem, live, ok, fp, lr, restore⟩ :=
    empty_ring_return base b bImage bLive bPC bAligned bFrame (bWrite 144 writeEarliest)
      (bWrite 152 writeLatest) (bWrite 160 writeSpan) bSpan bCount bSeparate bEmpty bSaved
  rw [stack] at ret sp mem fp lr restore
  have keepsSaved (offset : Nat) (fit : offset + 8 ≤ 96) :
      b.mem.read64 (s.sp + BitVec.ofNat 64 offset) =
        s.mem.read64 (s.sp + BitVec.ofNat 64 offset) := by
    have apart : Separated (s.sp + BitVec.ofNat 64 offset) 8 timerAddress 8 := by
      intro i hi j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact timerPrivate _ (by omega) j hj
    rw [bMem, aMem]
    exact (wordStable s.mem timerAddress _ unset apart).2.2
  have keepsFP : b.mem.read64 s.sp = s.mem.read64 s.sp := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using keepsSaved 0 (by decide)
  have keepsLR : b.mem.read64 (s.sp + 8) = s.mem.read64 (s.sp + 8) := keepsSaved 8 (by decide)
  have whole := fetchedAppend base s a t _ _ reset (fetchedAppend base a b t _ _ delay scan)
  refine ⟨t, _, whole, ret.trans keepsLR, sp, ?_, live, ok, ?_, fp.trans keepsFP, lr.trans keepsLR, ?_⟩
  · rw [mem, bMem, aMem]
  · have apart (offset : Nat) (fit : offset + 8 ≤ 176) :
        Separated timerAddress 8 (s.sp + BitVec.ofNat 64 offset) 8 := by
      intro i hi j hj h
      apply timerPrivate (offset + j) (by omega) i hi
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact h.symm
    let resetMem := s.mem.write64 timerAddress unset
    have lo := (wordStable resetMem (s.sp + 144) timerAddress 0 (apart 144 (by decide))).2.2
    have mid := (wordStable (resetMem.write64 (s.sp + 144) 0) (s.sp + 152) timerAddress 0
      (apart 152 (by decide))).2.2
    have hi := (wordStable ((resetMem.write64 (s.sp + 144) 0).write64 (s.sp + 152) 0) (s.sp + 160)
      timerAddress 0 (apart 160 (by decide))).2.2
    rw [mem, bMem, aMem]
    exact hi.trans (mid.trans (lo.trans (word_roundtrip s.mem timerAddress unset)))
  · intro reg lo hi
    exact (restore reg lo hi).trans (keepsSaved _ (by omega))

/-- The common successful exit restores the saved frame and returns zero
with the incoming memory unchanged. -/
theorem finish_success_return (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 141) (aligned : s.spAligned = true)
    (frameReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset) 8 = true) :
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.sp = s.sp + 176 ∧ t.mem = s.mem ∧
      t.status = .Running ∧ value t 0#5 = 0 ∧
      value t 29#5 = s.mem.read64 s.sp ∧ value t 30#5 = s.mem.read64 (s.sp + 8) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
        value t r = s.mem.read64 (s.sp + BitVec.ofNat 64 (16 + 8 * (r.toNat - 19))) := by
  obtain ⟨a, statusRun, aPC, aMem, aSP, aLive, status, _⟩ := success_status base s image running pc
  have aImage : HasImage base a.mem := aMem.symm ▸ image
  have aAligned : a.spAligned = true := by simpa only [State.spAligned, aSP] using aligned
  have aRead (offset : Nat) (multiple : offset % 8 = 0) (fit : offset + 8 ≤ 96) :
      a.mem.canRead (a.sp + BitVec.ofNat 64 offset) 8 = true := by
    rw [aMem, aSP]
    exact frameReadable offset multiple fit
  obtain ⟨t, epilogue, ret, sp, mem, live, fp, lr, saved, regs⟩ :=
    detector_epilogue base a aImage aLive aPC aAligned aRead
  have whole := fetchedAppend base s a t _ _ statusRun epilogue
  rw [aSP, aMem] at ret fp lr saved
  rw [aSP] at sp
  exact ⟨t, _, whole, ret, sp, mem.trans aMem, live, (regs 0#5 (by decide)).trans status, fp, lr, saved⟩

end Quic.DetectLoss.ARM64
