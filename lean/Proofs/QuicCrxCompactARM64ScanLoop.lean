import Proofs.QuicCrxCompactARM64Scan

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def scanLoopTrace (base : Word) (slot : Nat → Word) (ranges : Nat → Word × Word)
    (i : Nat) (current : Word) : Nat → List Observation
  | 0 => [plain base 15, plain base 16]
  | n+1 =>
    let r := ranges (i+1)
    [plain base 15, plain base 16,
      ⟨⟨.fetch, site base 17, 4⟩, [⟨.read, slot (i+1), 16⟩], []⟩, plain base 18, plain base 19] ++
    if r.1.toNat ≤ current.toNat then []
    else [plain base 20, plain base 21] ++
      if r.2.toNat ≤ r.1.toNat then []
      else [plain base 22, plain base 23] ++ scanLoopTrace base slot ranges (i+1) r.2 n

def scanLoopEnd (ranges : Nat → Word × Word) (i : Nat) (current : Word) : Nat → Option Word
  | 0 => some current
  | n+1 => let r := ranges (i+1)
    if r.1.toNat ≤ current.toNat ∨ r.2.toNat ≤ r.1.toNat then none
    else scanLoopEnd ranges (i+1) r.2 n

structure ScanLoan (base : Word) (slot : Nat → Word) (ranges : Nat → Word × Word)
    (i n : Nat) (current : Word) (s : State) : Prop where
  pc : s.cpu.pc = site base 15
  live : s.cpu.status = .Running
  image : Image base s.cpu.mem
  counter : (reg s.cpu 8#5).toNat = n+1
  endReg : reg s.cpu 5#5 = current
  currentSlot : reg s.cpu 6#5 = slot i
  stepSlot : ∀ j, slot (j+1) = offset (slot j) 16
  readRange : ∀ j, i < j → j ≤ i+n →
    s.cpu.mem.canRead (slot j) 8 = true ∧ s.cpu.mem.canRead (offset (slot j) 8) 8 = true
  data : ∀ j, i < j → j ≤ i+n →
    s.cpu.mem.read64 (slot j) = (ranges j).1 ∧ s.cpu.mem.read64 (offset (slot j) 8) = (ranges j).2

structure ScanResult (base : Word) (last : Option Word) (s t : State) : Prop where
  pc : t.cpu.pc = site base (if last.isSome then 24 else 68)
  lastReg : ∀ final, last = some final → reg t.cpu 5#5 = final
  state : {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate} = s.cpu
  outside : t.outside = s.outside
  preserved : ∀ r : BitVec 5, r.toNat < 5 ∨ 9 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r

theorem scanFrameTrans {s t u : State} (last : Option Word) (base : Word)
    (finish : ScanResult base last t u)
    (shell : {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate} = s.cpu)
    (outside : t.outside = s.outside)
    (regs : ∀ r : BitVec 5, r.toNat < 5 ∨ 9 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r) :
    ScanResult base last s u := by
  refine ⟨finish.pc, finish.lastReg, ?_, finish.outside.trans outside, ?_⟩
  · have rename := congrArg (fun cpu : CPU =>
      {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate}) finish.state
    exact rename.trans shell
  · intro r preserved
    exact (finish.preserved r preserved).trans (regs r preserved)

theorem scanLoop {base stop : Word} {slot : Nat → Word} {ranges : Nat → Word × Word}
    {i n : Nat} {current : Word} {s : State}
    (loan : ScanLoan base slot ranges i n current s)
    (away : ∀ j : Fin words.length, site base j.val ≠ stop) :
    ∃ t, Chain (step base stop) s (scanLoopTrace base slot ranges i current n) t ∧
      ScanResult base (scanLoopEnd ranges i current n) s t := by
  induction n generalizing i current s with
  | zero =>
    let t := countedScan base s
    have one : reg s.cpu 8#5 = 1#64 := BitVec.eq_of_toNat_eq loan.counter
    refine ⟨t, scanCounterStep loan.pc loan.live loan.image away, ?_⟩
    refine ⟨?_, ?_, ?_, rfl, ?_⟩
    · simp [t, countedScan, scanTestPC, one, scanLoopEnd, State.setPC]
    · intro final eq
      have same : current = final := Option.some.inj eq
      rw [← same, ← loan.endReg]
      simp [t, countedScan, State.setPC, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write]
    · cases s
      rfl
    · intro r kept
      have ne : r ≠ 8#5 := by rintro rfl; simp at kept
      simp [t, countedScan, State.setPC, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, ne]
  | succ n ih =>
    let a := countedScan base s
    let b := loadedScanRange base a
    let c := checkedNext base b
    let range := ranges (i+1)
    have nonfinal : reg s.cpu 8#5 ≠ 1#64 := by
      intro eq
      have h := loan.counter
      rw [eq] at h
      change 1 = n+1+1 at h
      omega
    have aPC : a.cpu.pc = site base 17 := by
      simp [a, countedScan, scanTestPC, nonfinal, State.setPC]
    have addr : nextRangeAddress a = slot (i+1) := by
      have same : reg a.cpu 6#5 = reg s.cpu 6#5 := by
        simp [a, countedScan, State.setPC, State.setPState, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write]
      change offset (reg a.cpu 6#5) 16 = _
      rw [same, loan.currentSlot, loan.stepSlot]
    have grants := loan.readRange (i+1) (by omega) (by omega)
    have data := loan.data (i+1) (by omega) (by omega)
    have hcnt := scanCounterStep loan.pc loan.live loan.image away
    have hload := readScanRange aPC loan.live loan.image away
      (by rw [addr]; exact grants.1) (by rw [addr]; exact grants.2)
    have hcheck := checkNextRange (s := b) rfl loan.live loan.image away
    have sameEnd : reg b.cpu 5#5 = current := by
      rw [← loan.endReg]
      simp [b, a, loadedScanRange, countedScan, State.setPC, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    have lo : reg b.cpu 7#5 = range.1 := by
      have regLoad : reg b.cpu 7#5 = s.cpu.mem.read64 (nextRangeAddress a) := by
        simp [b, loadedScanRange, a, countedScan, State.setPC, State.setPState, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write]
      rw [regLoad, addr]
      exact data.1
    have hi : reg b.cpu 9#5 = range.2 := by
      have regLoad : reg b.cpu 9#5 = s.cpu.mem.read64 (offset (nextRangeAddress a) 8) := by
        simp [b, loadedScanRange, a, countedScan, State.setPC, State.setPState, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write]
      rw [regLoad, addr]
      exact data.2
    have run := chainAppend hcnt (chainAppend hload hcheck)
    have cMem : c.cpu.mem = s.cpu.mem := by
      simp [c, checkedNext]
      split <;> rfl
    have cLive : c.cpu.status = .Running := by
      simp [c, checkedNext]
      split <;> exact loan.live
    have shell : {c.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate} = s.cpu := by
      simp only [c, checkedNext]
      split <;> (cases s; rfl)
    have preserve (r : BitVec 5) (bound : r.toNat < 5 ∨ 9 < r.toNat) :
        c.cpu.regs.read r = s.cpu.regs.read r := by
      have n5 : r ≠ 5#5 := by rintro rfl; simp at bound
      have n6 : r ≠ 6#5 := by rintro rfl; simp at bound
      have n7 : r ≠ 7#5 := by rintro rfl; simp at bound
      have n8 : r ≠ 8#5 := by rintro rfl; simp at bound
      have n9 : r ≠ 9#5 := by rintro rfl; simp at bound
      simp only [c, checkedNext]
      split <;>
        simp [b, a, loadedScanRange, countedScan, State.setPC, State.setPState, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write, n5, n6, n7, n8, n9]
    by_cases gap : range.1.toNat ≤ current.toNat
    · refine ⟨c, ?_, ?_⟩
      · simpa [scanLoopTrace, nextCheckTrace, sameEnd, lo, hi, addr, range, gap] using run
      · refine ⟨?_, ?_, shell, rfl, preserve⟩
        · simp [c, checkedNext, sameEnd, lo, gap, scanLoopEnd, range, State.setPC]
        · simp [scanLoopEnd, range, gap]
    · by_cases empty : range.2.toNat ≤ range.1.toNat
      · refine ⟨c, ?_, ?_⟩
        · simpa [scanLoopTrace, nextCheckTrace, sameEnd, lo, hi, addr, range, gap, empty] using run
        · refine ⟨?_, ?_, shell, rfl, preserve⟩
          · simp [c, checkedNext, sameEnd, lo, hi, gap, empty, scanLoopEnd, range, State.setPC]
          · simp [scanLoopEnd, range, gap, empty]
      · have cPC : c.cpu.pc = site base 15 := by
          simp [c, checkedNext, sameEnd, lo, hi, gap, empty, State.setPC]
        have cCounter : (reg c.cpu 8#5).toNat = n+1 := by
          have keep : reg c.cpu 8#5 = reg s.cpu 8#5 - 1 := by
            simp only [c, checkedNext, sameEnd, lo, hi, gap, empty, false_or, if_false, if_true]
            simp [a, b, countedScan, loadedScanRange, State.setPC, State.setPState,
              State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
          rw [keep, BitVec.toNat_sub, loan.counter]
          have bound := (reg s.cpu 8#5).isLt
          rw [loan.counter] at bound
          have modArg : 2^64 - 1 + (n+1+1) = (n+1) + 2^64 := by omega
          change (2^64 - 1 + (n+1+1)) % 2^64 = _
          rw [modArg, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have cEnd : reg c.cpu 5#5 = range.2 := by
          simp [c, checkedNext, sameEnd, lo, hi, gap, empty, State.setPC,
            State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
        have cSlot : reg c.cpu 6#5 = slot (i+1) := by
          simp only [c, checkedNext, sameEnd, lo, hi, gap, empty, false_or, if_false, if_true]
          simpa [b, loadedScanRange, State.setPC, State.setPState, State.writeReg64,
            State.readReg64, RegFile.read, RegFile.write] using addr
        have nextLoan : ScanLoan base slot ranges (i+1) n range.2 c := by
          refine ⟨cPC, cLive, cMem ▸ loan.image, cCounter, cEnd, cSlot, loan.stepSlot, ?_, ?_⟩
          · intro j lo hi
            rw [cMem]
            exact loan.readRange j (by omega) (by omega)
          · intro j lo hi
            rw [cMem]
            exact loan.data j (by omega) (by omega)
        obtain ⟨t, continuation, facts⟩ := ih nextLoan
        refine ⟨t, ?_, ?_⟩
        · simpa [scanLoopTrace, nextCheckTrace, sameEnd, lo, hi, addr, range, gap, empty,
            List.append_assoc] using chainAppend run continuation
        · simpa [scanLoopEnd, range, gap, empty] using scanFrameTrans _ _ facts shell rfl preserve

end Quic.CrxCompact.ARM64
