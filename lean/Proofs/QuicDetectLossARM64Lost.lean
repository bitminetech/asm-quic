import Proofs.QuicDetectLossARM64Frame
import Proofs.QuicDetectLossARM64Remove

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private abbrev addr := instructionAddress

private def lostInFlight (s : State) : Prop := (value s 9#5 >>> (24 : Nat)) &&& 4 ≠ 0#64
def lostElicit (s : State) : Prop := (value s 9#5 >>> (24 : Nat)) &&& 2 ≠ 0#64

private instance (s : State) : Decidable (lostInFlight s) := by unfold lostInFlight; infer_instance
private instance (s : State) : Decidable (lostElicit s) := by unfold lostElicit; infer_instance

structure SweepOwned (base : Word) (s : State) (rows : List HistoryEntry) (old : Option SpanSweep) (current : Word) : Prop where
  history : HistoryWords s.mem (s.mem.read64 (s.sp + 128)) rows
  capacity : rows.length < 2^64
  count : s.mem.read64 (s.sp + 136) = BitVec.ofNat 64 rows.length
  frame : Separated base (4 * words.length) s.sp 176
  writable : ∀ off : Nat, off ∈ [128, 136, 144, 152, 160] → s.mem.canWrite (s.sp + BitVec.ofNat 64 off) 8 = true
  readable : ∀ off : Nat, off ∈ [128, 136, 144, 152, 160] → s.mem.canRead (s.sp + BitVec.ofNat 64 off) 8 = true
  priorOrder : (s.mem.read64 (s.sp + 144)).toNat ≤ current.toNat
  previousOrder : (s.mem.read64 (s.sp + 152)).toNat ≤ current.toNat
  encodes : let low := (s.mem.read64 (s.sp + 144)).toNat
    let high := (s.mem.read64 (s.sp + 152)).toNat
    let size := (s.mem.read64 (s.sp + 160)).toNat
    match old with
    | none => low = 0 ∧ size = 0
    | some p => low = p.earliest ∧ high = p.last ∧ size = p.best ∧ 0 < p.earliest

private theorem do_cursor_step (base : Word) (s : State) (rows : List HistoryEntry)
    (old : Option SpanSweep) (owned : SweepOwned base s rows old (value s 11#5))
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 101) (aligned : s.spAligned = true) :
    let current := value s 11#5
    let step := cursorStep (rows, old) current.toNat
    let spent := rows.takeWhile (fun row => decide (row.timeSent < current.toNat))
    let cursor := s.mem.read64 (s.sp + 128) + BitVec.ofNat 64 (24 * spent.length)
    let count := BitVec.ofNat 64 step.1.length
    let m := (s.mem.write64 (s.sp + 128) cursor).write64 (s.sp + 136) count
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 127 ∧ t.status = .Running ∧ t.sp = s.sp ∧ HasImage base t.mem ∧
      t.mem = (match step.2 with
        | none => m
        | some span => ((m.write64 (s.sp + 144) (BitVec.ofNat 64 span.earliest)).write64
            (s.sp + 152) (BitVec.ofNat 64 span.last)).write64 (s.sp + 160) (BitVec.ofNat 64 span.best)) ∧
      HistorySaved s t := by
  obtain ⟨t, size, run, tPC, tLive, tSP, tMem, tCode, cursorEq, keep⟩ :=
    fetched_cursor_step base s rows old image running pc aligned owned.history owned.capacity owned.count
      owned.frame owned.writable owned.readable owned.priorOrder owned.previousOrder (by cases old <;> exact owned.encodes)
  have word (v : Word) : BitVec.ofNat 64 v.toNat = v := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt v.isLt]
  refine ⟨t, _, run, tPC, tLive, tSP, tCode, ?_, keep⟩
  simp only [show (11 : BitVec 5) = 11#5 from rfl] at cursorEq
  rw [cursorEq]
  simp only [word]
  exact tMem

/-- Newly lost slot processing reaches record removal with the flight
maximum updated and the qualifying ACK-history step applied. -/
theorem accumulate_lost_record (base : Word) (s : State) (rows : List HistoryEntry)
    (old : Option SpanSweep)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 91) (aligned : s.spAligned = true)
    (firstReadable : s.mem.canRead (value s 19#5 + 2288) 8 = true)
    (owned : SweepOwned base s rows old (value s 11#5)) :
    let current := value s 11#5
    let first := s.mem.read64 (value s 19#5 + 2288)
    let scan := lostElicit s ∧ first.toNat < current.toNat
    let step := cursorStep (rows, old) current.toNat
    let spent := rows.takeWhile (fun row => decide (row.timeSent < current.toNat))
    let cursor := s.mem.read64 (s.sp + 128) + BitVec.ofNat 64 (24 * spent.length)
    let count := BitVec.ofNat 64 step.1.length
    let m := (s.mem.write64 (s.sp + 128) cursor).write64 (s.sp + 136) count
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 127 ∧ t.status = .Running ∧ t.sp = s.sp ∧ HasImage base t.mem ∧
      t.mem = (if scan then
        match step.2 with
        | none => m
        | some span => ((m.write64 (s.sp + 144) (BitVec.ofNat 64 span.earliest)).write64
            (s.sp + 152) (BitVec.ofNat 64 span.last)).write64 (s.sp + 160) (BitVec.ofNat 64 span.best)
        else s.mem) ∧
      (value t 26#5).toNat = (if lostInFlight s then max current.toNat (value s 26#5).toNat
        else (value s 26#5).toNat) ∧
      ∀ r : BitVec 5, r ≠ 26#5 → r.toNat < 9 ∨ 14 < r.toNat → value t r = value s r := by
  let first := s.mem.read64 (value s 19#5 + 2288)
  let admitted := lostElicit s ∧ first.toNat < (value s 11#5).toNat
  obtain ⟨a, flags, aPC, aMem, aSP, aLive, latest, regs⟩ := lost_flags_guard base s image running pc
  change a.pc = addr base (if lostElicit s then 98 else 127) at aPC
  have aImage : HasImage base a.mem := by rw [aMem]; exact image
  have aStable (r : BitVec 5) (h26 : r ≠ 26#5) (outside : r.toNat < 9 ∨ 14 < r.toNat) :
      value a r = value s r := by
    apply regs r _ h26
    intro h
    rw [h] at outside
    exact (by decide : ¬ ((12#5).toNat < 9 ∨ 14 < (12#5).toNat)) outside
  by_cases elicited : lostElicit s
  · rw [if_pos elicited] at aPC
    have aConn := regs 19#5 (by decide) (by decide)
    have aTime := regs 11#5 (by decide) (by decide)
    have allowed : a.mem.canRead (value a 19 + 2288) 8 = true := by
      rw [show value a 19 = value s 19#5 from aConn, aMem]
      exact firstReadable
    obtain ⟨b, rtt, target, bMem, bSP, bLive, bRegs⟩ := first_rtt_guard base a aImage aLive aPC allowed
    have memory := bMem.trans aMem
    have stack := bSP.trans aSP
    have bImage : HasImage base b.mem := by rw [memory]; exact image
    have bLatest := (congrArg BitVec.toNat (bRegs 26#5 (by decide))).trans latest
    have bCurrent := (bRegs 11#5 (by decide)).trans aTime
    have gate := fetchedAppend base s a b _ _ flags rtt
    have target' : b.pc = addr base (if (value s 11#5).toNat ≤ first.toNat then 127 else 101) := by
      rwa [aTime, show value a 19 = value s 19#5 from aConn, aMem] at target
    have outside9 (r : BitVec 5) (outside : r.toNat < 9 ∨ 14 < r.toNat) : r ≠ 9 := by
      intro h
      rw [h] at outside
      exact (by decide : ¬ ((9#5).toNat < 9 ∨ 14 < (9#5).toNat)) outside
    have bStable (r : BitVec 5) (h26 : r ≠ 26#5) (outside : r.toNat < 9 ∨ 14 < r.toNat) :
        value b r = value s r := (bRegs r (outside9 r outside)).trans (aStable r h26 outside)
    by_cases beyond : first.toNat < (value s 11#5).toNat
    · rw [if_neg (Nat.not_le_of_gt beyond)] at target'
      have bAligned : b.spAligned = true := by simpa only [State.spAligned, stack] using aligned
      have bOwned : SweepOwned base b rows old (value b 11#5) := by
        constructor
        · rw [memory, stack]; exact owned.history
        · exact owned.capacity
        · rw [memory, stack]; exact owned.count
        · rw [stack]; exact owned.frame
        · rw [memory, stack]; exact owned.writable
        · rw [memory, stack]; exact owned.readable
        · rw [memory, stack, bCurrent]; exact owned.priorOrder
        · rw [memory, stack, bCurrent]; exact owned.previousOrder
        · rw [memory, stack]; exact owned.encodes
      obtain ⟨t, trace, sweep, next, live, sp, code, patch, saved⟩ :=
        do_cursor_step base b rows old bOwned bImage bLive target' bAligned
      have run := fetchedAppend base s b t _ _ gate sweep
      refine ⟨t, _, run, next, live, sp.trans stack, code, ?_, ?_, ?_⟩
      · rw [if_pos (show admitted from ⟨elicited, beyond⟩)]
        rwa [memory, stack, bCurrent] at patch
      · exact (congrArg BitVec.toNat (saved 26#5 (by decide))).trans bLatest
      · intro r h26 outside
        exact (saved r outside).trans (bStable r h26 outside)
    · rw [if_pos (Nat.le_of_not_gt beyond)] at target'
      refine ⟨b, _, gate, target', bLive, stack, bImage, ?_, bLatest, bStable⟩
      rw [if_neg (show ¬ admitted from fun h => beyond h.2)]
      exact memory
  · rw [if_neg elicited] at aPC
    refine ⟨a, _, flags, aPC, aLive, aSP, aImage, ?_, latest, aStable⟩
    rw [if_neg (show ¬ admitted from fun h => elicited h.1)]
    exact aMem

def lostScratch (s : State) (rows : List HistoryEntry) (old : Option SpanSweep) : Memory :=
  let current := value s 11#5
  let first := s.mem.read64 (value s 19#5 + 2288)
  let step := cursorStep (rows, old) current.toNat
  let spent := rows.takeWhile (fun row => decide (row.timeSent < current.toNat))
  let cursor := s.mem.read64 (s.sp + 128) + BitVec.ofNat 64 (24 * spent.length)
  let count := BitVec.ofNat 64 step.1.length
  let m := (s.mem.write64 (s.sp + 128) cursor).write64 (s.sp + 136) count
  if lostElicit s ∧ first.toNat < current.toNat then
    match step.2 with
    | none => m
    | some span => ((m.write64 (s.sp + 144) (BitVec.ofNat 64 span.earliest)).write64
        (s.sp + 152) (BitVec.ofNat 64 span.last)).write64 (s.sp + 160) (BitVec.ofNat 64 span.best)
  else s.mem

/-- The classified-lost branch returns to the scan head after the cursor
update and linked removal. The conditional leaf dependency is explicit. -/
theorem finish_lost_iteration (base : Word) (s : State) (rows : List HistoryEntry)
    (old : Option SpanSweep) (writes : Word → Prop)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 91) (aligned : s.spAligned = true)
    (firstReadable : s.mem.canRead (value s 19#5 + 2288) 8 = true)
    (owned : SweepOwned base s rows old (value s 11#5))
    (removeReady : ∀ a : State, a.pc = addr base 127 → a.sp = s.sp →
      a.mem = lostScratch s rows old → a.status = .Running →
      value a 0#5 = value s 0#5 → value a 19#5 = value s 19#5 →
      value a 27#5 = value s 27#5 → LostRemovalPremise base writes a) :
    let firstMem := lostScratch s rows old
    ∃ (t : State) (events : List MachineEvent), Fetched (program base) s events t ∧
      t.pc = addr base 55 ∧ t.sp = s.sp ∧ t.status = .Running ∧ HasImage base t.mem ∧
      t.mem.read64 (value s 0#5 + 16) = firstMem.read64 (value s 0#5 + 16) &&& ~~~(0x1000000 : Word) ∧
      (∀ address, ¬ writes address → t.mem.cells address = firstMem.cells address) ∧
      (value t 26#5).toNat = (if lostInFlight s then max (value s 11#5).toNat (value s 26#5).toNat
        else (value s 26#5).toNat) ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → r ≠ 26#5 → value t r = value s r := by
  obtain ⟨a, flagsTrace, flags, aPC, aLive, aSP, aCode, aMemory, aMax, aRegs⟩ :=
    accumulate_lost_record base s rows old image running pc aligned firstReadable owned
  have aRecord := aRegs 0#5 (by decide) (by decide)
  have aConn := aRegs 19#5 (by decide) (by decide)
  have aState := aRegs 27#5 (by decide) (by decide)
  have aPatch : a.mem = lostScratch s rows old := aMemory
  have ready := removeReady a aPC aSP aPatch aLive aRecord aConn aState
  obtain ⟨t, goneTrace, gone, tPC, tSP, tLive, tCode, inactive, frame, regs⟩ :=
    remove_lost_linked base a writes aCode aLive aPC ready
  have whole := fetchedAppend base s a t _ _ flags gone
  refine ⟨t, _, whole, tPC, tSP.trans aSP, tLive, tCode, ?_, ?_, ?_, ?_⟩
  · rwa [aRecord, aPatch] at inactive
  · intro address outside
    rw [← aPatch]
    exact frame address outside
  · exact (congrArg BitVec.toNat (regs 26#5 (by decide) (by decide))).trans aMax
  · intro r lo hi notMax
    exact (regs r lo hi).trans (aRegs r notMax (Or.inr (by omega)))

end Quic.DetectLoss.ARM64
