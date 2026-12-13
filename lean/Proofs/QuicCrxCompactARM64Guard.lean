import Proofs.QuicCrxCompactARM64ScanReference

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline Quic.Reference.CrxCompact

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def firstVerdict (lo hi taken : Word) : Nat × Nat :=
  if hi.toNat ≤ lo.toNat then (10, 68)
  else if taken = 0#64 then (11, 14)
  else if lo ≠ 0#64 then (12, 68)
  else if hi.toNat < taken.toNat then (14, 68)
  else (14, 14)

def rangesGuardTrace (base space taken : Word) (ranges : Nat → Word × Word) : Nat → List Observation
  | 0 => []
  | n+1 =>
    let r := ranges 0
    let v := firstVerdict r.1 r.2 taken
    firstScanTrace base (slotAt space 0) ++
      ((List.range (v.1-8)).map fun i => plain base (8+i)) ++
      if v.2 = 14 then plain base 14 :: scanLoopTrace base (slotAt space) ranges 0 r.2 n else []

def rangesGuardEnd (taken : Word) (ranges : Nat → Word × Word) : Nat → Option Word
  | 0 => some 0#64
  | n+1 =>
    let r := ranges 0
    if (firstVerdict r.1 r.2 taken).2 = 14 then scanLoopEnd ranges 0 r.2 n else none

theorem firstVerdictOk (lo hi taken : Word) :
    (firstVerdict lo hi taken).2 = 14 ↔
      lo.toNat < hi.toNat ∧ (taken = 0#64 ∨ lo = 0#64 ∧ taken.toNat ≤ hi.toNat) := by
  unfold firstVerdict
  split
  · rename_i blocked
    have limit : ¬ lo.toNat < hi.toNat := by omega
    simp [limit]
  · rename_i good
    have width : lo.toNat < hi.toNat := by omega
    rw [and_iff_right width]
    split
    · rename_i zero
      simp [zero]
    · rename_i consumed
      simp only [consumed, false_or]
      split
      · rename_i nz
        simp [nz]
      · rename_i nonzeroFalse
        have z : lo = 0#64 := Classical.byContradiction nonzeroFalse
        rw [and_iff_right z]
        split <;> simp_all

private theorem firstVerdictCases (lo hi taken : Word) :
    (firstVerdict lo hi taken).2 = 14 ∨ (firstVerdict lo hi taken).2 = 68 := by
  unfold firstVerdict
  split
  · exact Or.inr rfl
  · split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · split
        · exact Or.inr rfl
        · exact Or.inl rfl

theorem rangesGuardReference (taken : Word) (ranges : Nat → Word × Word) (n : Nat) :
    let rs := rangeSeries ranges 0 n
    let pref := taken = 0#64 ∨ rs.head?.any (fun r => r.start == 0 && taken.toNat ≤ r.stop)
    let shape := rs.all (fun r => r.start < r.stop) = true ∧ separated rs = true ∧ pref
    ((rangesGuardEnd taken ranges n).isSome ↔ shape ∨ n = 0) ∧
    (∀ e, rangesGuardEnd taken ranges n = some e → e.toNat = endOf rs) := by
  cases n with
  | zero => simp [rangesGuardEnd, rangeSeries, endOf]
  | succ n =>
    let r := ranges 0
    have zero (v : Word) : v.toNat = 0 ↔ v = 0#64 :=
      ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => by rw [h]; rfl⟩
    have exactScan := scanEndReference ranges 0 n
    dsimp only at exactScan
    simp only [rangeSeries, rangesGuardEnd]
    change _ ∧ (∀ e, (if (firstVerdict r.1 r.2 taken).2 = 14 then
      scanLoopEnd ranges 0 r.2 n else none) = some e → e.toNat = endOf (rangeSeries ranges 0 (n+1)))
    rw [exactScan]
    have endNat := rangeSeriesEnd ranges 0 n
    simp only [Nat.zero_add] at endNat
    by_cases h : (firstVerdict r.1 r.2 taken).2 = 14
    · have first := (firstVerdictOk r.1 r.2 taken).mp h
      constructor
      · have cond : (firstVerdict (ranges 0).1 (ranges 0).2 taken).2 = 14 := h
        rw [if_pos cond]
        have nonemptyRange : (toRange (ranges 0)).start < (toRange (ranges 0)).stop := first.1
        have pref : taken = 0#64 ∨
            (((toRange (ranges 0) :: rangeSeries ranges (0+1) n).head?).any
              (fun r => r.start == 0 && taken.toNat ≤ r.stop)) = true := by
          simpa [toRange, zero] using first.2
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, nonemptyRange,
          true_and, pref, and_true, Nat.succ_ne_zero, or_false]
        split
        · rename_i ok
          have exact := ok
          exact ⟨fun _ => ⟨exact.2, exact.1⟩, fun _ => rfl⟩
        · rename_i bad
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          intro both
          exact bad ⟨both.2, both.1⟩
      · rw [if_pos h, endNat]
        split <;> simp_all
    · constructor
      · have cond : ¬ (firstVerdict (ranges 0).1 (ranges 0).2 taken).2 = 14 := h
        rw [if_neg cond]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, Nat.succ_ne_zero, or_false]
        rintro ⟨widths, _, contiguous⟩
        have width : (ranges 0).1.toNat < (ranges 0).2.toNat := by
          simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at widths
          exact widths.1
        have prefixReady : taken = 0#64 ∨ ((ranges 0).1 = 0#64 ∧ taken.toNat ≤ (ranges 0).2.toNat) := by
          simpa [toRange, zero] using contiguous
        exact h ((firstVerdictOk r.1 r.2 taken).mpr ⟨width, prefixReady⟩)
      · simp [h]

theorem guardedRanges {base stop space : Word} {s : State} {n : Nat} {taken : Word}
    (pc : s.cpu.pc = site base (if n = 0 then 24 else 6))
    (live : s.cpu.status = .Running) (img : Image base s.cpu.mem)
    (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (spaceReg : reg s.cpu 0#5 = space) (takeReg : reg s.cpu 4#5 = taken)
    (countReg : (reg s.cpu 2#5).toNat = n) (zeroReg : reg s.cpu 5#5 = 0#64)
    (read : ∀ j < n, s.cpu.mem.canRead (slotAt space j) 8 = true ∧
      s.cpu.mem.canRead (offset (slotAt space j) 8) 8 = true) :
    let ranges := rangeWords s.cpu.mem space
    ∃ t, Chain (step base stop) s (rangesGuardTrace base space taken ranges n) t ∧
      ScanResult base (rangesGuardEnd taken ranges n) s t := by
  dsimp only
  cases n with
  | zero =>
    refine ⟨s, .nil _, pc, ?_, ?_, rfl, fun _ _ => rfl⟩
    · intro v h
      have eq : 0#64 = v := Option.some.inj h
      exact zeroReg.trans eq
    · cases s
      rfl
  | succ n =>
    let p := slotAt space 0
    let a := scannedFirst base s
    let rs := rangeWords s.cpu.mem space
    let r := rs 0
    have addr : firstRangeAddress s = p := by
      change offset (reg s.cpu 0#5) rangesOffset = _
      rw [spaceReg]
      rfl
    have firstRead := read 0 (by omega)
    have entered := firstScan (by simpa using pc) live img away
      (by rw [addr]; exact firstRead.1) (by rw [addr]; exact firstRead.2)
    obtain ⟨b, hcheck, bPC, bShell, bOutside⟩ := checkFirstRange (s := a) rfl live img away
    have regsB : b.cpu.regs = a.cpu.regs := by
      have eq := congrArg Arm64.State.regs bShell
      exact eq
    have memB : b.cpu.mem = s.cpu.mem := by
      have eq := congrArg Arm64.State.mem bShell
      exact eq
    have liveB : b.cpu.status = .Running := by
      have eq := congrArg Arm64.State.status bShell
      exact eq.trans live
    have imageB : Image base b.cpu.mem := by rw [memB]; exact img
    have loA : reg a.cpu 7#5 = r.1 := by
      simp [a, scannedFirst, addr, rs, r, rangeWords, p, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    have hiA : reg a.cpu 5#5 = r.2 := by
      simp [a, scannedFirst, addr, rs, r, rangeWords, p, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write]
    have takeA : reg a.cpu 4#5 = taken := by
      simpa [a, scannedFirst, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
        using takeReg
    have verdict : prefixCheck a.cpu = firstVerdict r.1 r.2 taken := by
      simp [prefixCheck, firstVerdict, loA, hiA, takeA]
    have shell : {b.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate} = s.cpu := by
      have eq := congrArg (fun cpu : CPU =>
        {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate}) bShell
      exact eq.trans (by cases s; rfl)
    have preserve (r : BitVec 5) (keep : r.toNat < 5 ∨ 9 < r.toNat) :
        b.cpu.regs.read r = s.cpu.regs.read r := by
      have n5 : r ≠ 5#5 := by rintro rfl; simp at keep
      have n6 : r ≠ 6#5 := by rintro rfl; simp at keep
      have n7 : r ≠ 7#5 := by rintro rfl; simp at keep
      rw [regsB]
      simp [a, scannedFirst, State.setPC, State.writeReg64, RegFile.read, RegFile.write, n5, n6, n7]
    rw [verdict] at bPC
    have trace := chainAppend entered hcheck
    have outsideB : b.outside = s.outside := bOutside
    by_cases accepted : (firstVerdict r.1 r.2 taken).2 = 14
    · let c : State := {b with cpu := (b.cpu.writeReg64 (g 8) (reg b.cpu 2#5)).setPC (site base 15)}
      have setup : Chain (step base stop) b [plain base 14] c :=
        startScan (bPC.trans (congrArg (site base) accepted)) liveB imageB away
      have countC : (reg c.cpu 8#5).toNat = n+1 := by
        have eq : reg c.cpu 8#5 = reg b.cpu 2#5 := by
          simp [c, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
        rw [eq]
        change (b.cpu.regs.read 2#5).toNat = _
        rw [preserve 2#5 (by decide)]
        exact countReg
      have loanc : ScanLoan base (slotAt space) rs 0 n r.2 c := by
        refine ⟨rfl, liveB, imageB, countC, ?_, ?_, slotSucc space, ?_, ?_⟩
        · change (c.cpu.regs.read 5#5) = _
          simpa [c, State.setPC, State.writeReg64, RegFile.read, RegFile.write, regsB] using hiA
        · change c.cpu.regs.read 6#5 = _
          have aSlot : reg a.cpu 6#5 = p := by
            simpa [a, scannedFirst, State.setPC, State.writeReg64, State.readReg64,
              RegFile.read, RegFile.write] using addr
          simpa [c, State.setPC, State.writeReg64, RegFile.read, RegFile.write, regsB]
            using aSlot
        · intro j hj hi
          change b.cpu.mem.canRead (slotAt space j) 8 = true ∧
            b.cpu.mem.canRead (offset (slotAt space j) 8) 8 = true
          rw [memB]
          exact read j (by omega)
        · intro j hj hi
          change b.cpu.mem.read64 (slotAt space j) = (rs j).1 ∧
            b.cpu.mem.read64 (offset (slotAt space j) 8) = (rs j).2
          rw [memB]
          exact ⟨rfl,rfl⟩
      obtain ⟨t, run, result⟩ := scanLoop loanc away
      refine ⟨t, ?_, ?_⟩
      · have hx := chainAppend trace (chainAppend setup run)
        simpa [rangesGuardTrace, addr, firstCheckTrace, verdict, accepted, rs, r,
          List.append_assoc] using hx
      · have old : {c.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate} = s.cpu := shell
        have kept (r : BitVec 5) (h : r.toNat < 5 ∨ 9 < r.toNat) : c.cpu.regs.read r = s.cpu.regs.read r := by
          have ne : r ≠ 8#5 := by rintro rfl; simp at h
          simpa [c, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, ne]
            using preserve r h
        simpa [rangesGuardEnd, accepted, r, rs] using scanFrameTrans _ _ result old outsideB kept
    · have rejected : (firstVerdict r.1 r.2 taken).2 = 68 :=
        (firstVerdictCases r.1 r.2 taken).resolve_left accepted
      refine ⟨b, ?_, ?_, ?_, shell, outsideB, preserve⟩
      · simpa [rangesGuardTrace, firstCheckTrace, verdict, accepted, r, rs, addr] using trace
      · simpa [rangesGuardEnd, accepted, r, rs, rejected] using bPC
      · simp [rangesGuardEnd, accepted, r, rs]

end Quic.CrxCompact.ARM64
