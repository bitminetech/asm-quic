import Proofs.QuicCrxCompactARM64Retire

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure SlotGeometry (base : Word) (slot : Nat → Word) where
  stepSlot : ∀ i, slot (i+1) = offset (slot i) 16
  codeApart : ∀ i j k, i < 4 → j < 16 → k < 288 → offset (slot i) j ≠ offset base k
  separate : ∀ i j x y, i < 4 → j < 4 → i ≠ j → x < 16 → y < 16 →
    offset (slot i) x ≠ offset (slot j) y

theorem rangeReadPreserved (m : Memory) (p x y q : Word) (n : Nat)
    (grant : m.canRead q n = true) : (storeRange m p x y).canRead q n = true :=
  wordReadPermPreserved _ _ _ _ _ (wordReadPermPreserved _ _ _ _ _ grant)

theorem rangePerm (m : Memory) (p x y : Word) : (storeRange m p x y).perm = m.perm := by
  simp only [storeRange, write64PermUnchanged]

theorem rangeWordsOutside (m : Memory) (p q x y : Word)
    (apart : ∀ i j, i < 16 → j < 16 → offset q i ≠ offset p j) :
    (storeRange m p x y).read64 q = m.read64 q ∧
    (storeRange m p x y).read64 (offset q 8) = m.read64 (offset q 8) := by
  unfold storeRange
  constructor
  · repeat rw [read64Unchanged]
    all_goals
      intro i j hi hj
      first
      | rw [offsetAdd]; exact apart i (8+j) (by omega) (by omega)
      | exact apart i j (by omega) (by omega)
  · repeat rw [read64Unchanged]
    all_goals
      intro i j hi hj
      first
      | rw [offsetAdd, offsetAdd]; exact apart (8+i) (8+j) (by omega) (by omega)
      | rw [offsetAdd]; exact apart (8+i) j (by omega) (by omega)

def shiftedTail (slot : Nat → Word) (ranges : Nat → Word × Word) (taken : Word)
    (m : Memory) (i : Nat) : Nat → Memory
  | 0 => m
  | n+1 =>
    let r := ranges (i+1)
    shiftedTail slot ranges taken (storeRange m (slot (i+1)) (r.1-taken) (r.2-taken)) (i+1) n

def shiftTailTrace (base : Word) (slot : Nat → Word) (i : Nat) : Nat → List Observation
  | 0 => [plain base 49, plain base 50]
  | n+1 =>
    [plain base 49, plain base 50, ⟨⟨.fetch, site base 51, 4⟩, [⟨.read, slot (i+1), 16⟩], []⟩] ++
      shiftIteration base (slot (i+1)) ++ shiftTailTrace base slot (i+1) n

structure ShiftLoan (base : Word) (slot : Nat → Word) (ranges : Nat → Word × Word)
    (taken : Word) (i n : Nat) (s : State) : Prop where
  pc : s.cpu.pc = site base 49
  live : s.cpu.status = .Running
  image : Image base s.cpu.mem
  counter : (reg s.cpu 8#5).toNat = n+1
  cursor : reg s.cpu 6#5 = slot i
  takeReg : reg s.cpu 4#5 = taken
  bound : i+n < 4
  readRange : ∀ j, i < j → j ≤ i+n → s.cpu.mem.canRead (slot j) 8 = true ∧
    s.cpu.mem.canRead (offset (slot j) 8) 8 = true
  writeRange : ∀ j, i < j → j ≤ i+n → s.cpu.mem.canWrite (slot j) 8 = true ∧
    s.cpu.mem.canWrite (offset (slot j) 8) 8 = true
  values : ∀ j, i < j → j ≤ i+n → s.cpu.mem.read64 (slot j) = (ranges j).1 ∧
    s.cpu.mem.read64 (offset (slot j) 8) = (ranges j).2

structure ShiftResult (base : Word) (finalMem : Memory) (s t : State) : Prop where
  pc : t.cpu.pc = site base 56
  memory : t.cpu.mem = finalMem
  preserved : ∀ r : BitVec 5, r.toNat < 6 ∨ 9 < r.toNat → reg t.cpu r = reg s.cpu r
  shell : {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu
  permissions : t.cpu.mem.perm = s.cpu.mem.perm
  saved : ∀ r : BitVec 5, 9 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r
  readGrants : ∀ q n, s.cpu.mem.canRead q n = true → t.cpu.mem.canRead q n = true
  image : Image base t.cpu.mem
  outside : t.outside = s.outside
  live : t.cpu.status = .Running

theorem shiftTailLoop {base stop : Word} {slot : Nat → Word} {ranges : Nat → Word × Word}
    {i n : Nat} {taken : Word} {s : State}
    (geometry : SlotGeometry base slot)
    (loan : ShiftLoan base slot ranges taken i n s)
    (away : ∀ j : Fin words.length, site base j.val ≠ stop) :
    ∃ t, Chain (step base stop) s (shiftTailTrace base slot i n) t ∧
      ShiftResult base (shiftedTail slot ranges taken s.cpu.mem i n) s t := by
  induction n generalizing i s with
  | zero =>
    let t := countedRange base s
    have one : reg s.cpu 8#5 = 1#64 := BitVec.eq_of_toNat_eq loan.counter
    refine ⟨t, rangeCounterStep loan.pc loan.live loan.image away, ?_, rfl, ?_, ?_, rfl, ?_, (fun _ _ h => h), loan.image, rfl, loan.live⟩
    · simp [t, countedRange, rangeTestPC, one, State.setPC]
    · intro r kept
      have ne : r ≠ 8#5 := by rintro rfl; simp at kept
      simp [t, countedRange, State.setPC, State.setPState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, ne]
    · cases s
      rfl
    · intro r h
      have n8 : r ≠ 8#5 := by rintro rfl; contradiction
      simp [t, countedRange, State.setPC, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, n8]
  | succ n ih =>
    let a := countedRange base s
    let b := loadedNextRange base a
    let c := shiftedRegisters base b
    let p := slot (i+1)
    let vals := ranges (i+1)
    have nonfinal : reg s.cpu 8#5 ≠ 1#64 := by
      intro eq
      have h := loan.counter
      rw [eq] at h
      change 1 = n+1+1 at h
      omega
    have aPC : a.cpu.pc = site base 51 := by
      simp [a, countedRange, rangeTestPC, nonfinal, State.setPC]
    have addr : nextRangeAddress a = p := by
      have same : reg a.cpu 6#5 = reg s.cpu 6#5 := by
        simp [a, countedRange, State.setPC, State.setPState, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write]
      change offset (reg a.cpu 6#5) 16 = _
      rw [same, loan.cursor]
      exact (geometry.stepSlot i).symm
    have bounds : i+1 < 4 := by have h := loan.bound; omega
    have rd := loan.readRange (i+1) (by omega) (by omega)
    have wr := loan.writeRange (i+1) (by omega) (by omega)
    have data := loan.values (i+1) (by omega) (by omega)
    have hcount := rangeCounterStep loan.pc loan.live loan.image away
    have hread := readNextRange aPC loan.live loan.image away
      (by rw [addr]; exact rd.1) (by rw [addr]; exact rd.2)
    have addrB : reg b.cpu 6#5 = p := by
      simpa [b, loadedNextRange, State.setPC, State.writeReg64, State.readReg64,
        RegFile.read, RegFile.write] using addr
    have x : reg b.cpu 7#5 = vals.1 := by
      have value : reg b.cpu 7#5 = s.cpu.mem.read64 (nextRangeAddress a) := by
        simp [b, loadedNextRange, a, countedRange, State.setPC, State.setPState,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      rw [value, addr]
      exact data.1
    have y : reg b.cpu 9#5 = vals.2 := by
      have value : reg b.cpu 9#5 = s.cpu.mem.read64 (offset (nextRangeAddress a) 8) := by
        simp [b, loadedNextRange, a, countedRange, State.setPC, State.setPState,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      rw [value, addr]
      exact data.2
    have tb : reg b.cpu 4#5 = taken := by
      rw [← loan.takeReg]
      simp [b, loadedNextRange, a, countedRange, State.setPC, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    have apart : ∀ j k, j < 16 → k < 288 → offset p j ≠ offset base k :=
      fun j k hj hk => geometry.codeApart (i+1) j k bounds hj hk
    have hshift := shiftCurrentRange (s := b) rfl loan.live loan.image away
      (by change b.cpu.mem.canWrite (reg b.cpu 6#5) 8 = true; rw [addrB]; exact wr.1)
      (by change b.cpu.mem.canWrite (offset (reg b.cpu 6#5) 8) 8 = true; rw [addrB]; exact wr.2)
      (by intro j k hj hk; change offset (reg b.cpu 6#5) j ≠ _; rw [addrB]; exact apart j k hj hk)
    have run := chainAppend hcount (chainAppend hread hshift)
    have mem : c.cpu.mem = storeRange s.cpu.mem p (vals.1-taken) (vals.2-taken) := by
      change storeRange s.cpu.mem (reg b.cpu 6#5) (reg b.cpu 7#5-reg b.cpu 4#5)
        (reg b.cpu 9#5-reg b.cpu 4#5) = _
      rw [addrB, x, y, tb]
    have perm : c.cpu.mem.perm = s.cpu.mem.perm := by rw [mem, rangePerm]
    have preserved (r : BitVec 5) (keep : r.toNat < 6 ∨ 9 < r.toNat) :
        reg c.cpu r = reg s.cpu r := by
      have n6 : r ≠ 6#5 := by rintro rfl; simp at keep
      have n7 : r ≠ 7#5 := by rintro rfl; simp at keep
      have n8 : r ≠ 8#5 := by rintro rfl; simp at keep
      have n9 : r ≠ 9#5 := by rintro rfl; simp at keep
      simp [c, shiftedRegisters, b, loadedNextRange, a, countedRange, State.setPC, State.setPState,
        State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n6, n7, n8, n9]
    have ccount : (reg c.cpu 8#5).toNat = n+1 := by
      have eq : reg c.cpu 8#5 = reg s.cpu 8#5 - 1 := by
        simp [c, shiftedRegisters, b, loadedNextRange, a, countedRange, State.setPC, State.setPState,
          State.setMem, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
      rw [eq, BitVec.toNat_sub, loan.counter]
      have bound := (reg s.cpu 8#5).isLt
      rw [loan.counter] at bound
      have modArg : 2^64 - 1 + (n+1+1) = (n+1) + 2^64 := by omega
      change (2^64 - 1 + (n+1+1)) % 2^64 = _
      rw [modArg, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have cAddr : reg c.cpu 6#5 = p := by
      simpa [c, shiftedRegisters, State.setPC, State.setMem, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write] using addrB
    have nextLoan : ShiftLoan base slot ranges taken (i+1) n c := by
      refine ⟨rfl, loan.live, ?_, ccount, cAddr, (preserved 4#5 (by decide)).trans loan.takeReg,
        (by have h := loan.bound; omega), ?_, ?_, ?_⟩
      · rw [mem]
        exact storeRangeImage loan.image apart _ _
      · intro j lower upper
        rw [mem]
        have grants := loan.readRange j (by omega) (by omega)
        exact ⟨rangeReadPreserved _ _ _ _ _ _ grants.1, rangeReadPreserved _ _ _ _ _ _ grants.2⟩
      · intro j lower upper
        rw [writePermUnchanged perm, writePermUnchanged perm]
        exact loan.writeRange j (by omega) (by omega)
      · intro j lower upper
        rw [mem]
        have distinct : ∀ x y, x < 16 → y < 16 → offset (slot j) x ≠ offset p y := by
          intro x y hx hy
          exact geometry.separate j (i+1) x y (by have h := loan.bound; omega) bounds (by omega) hx hy
        obtain ⟨same0, same8⟩ := rangeWordsOutside s.cpu.mem p (slot j) (vals.1-taken) (vals.2-taken) distinct
        rw [same0, same8]
        exact loan.values j (by omega) (by omega)
    obtain ⟨t, tail, result⟩ := ih nextLoan
    refine ⟨t, ?_, result.pc, ?_, ?_, ?_, result.permissions.trans perm, ?_, ?_, result.image, result.outside, result.live⟩
    · simpa [shiftTailTrace, addr, addrB, List.append_assoc] using chainAppend run tail
    · simpa [shiftedTail, mem, vals, p] using result.memory
    · intro r h
      exact (result.preserved r h).trans (preserved r h)
    · have eq := congrArg (fun cpu : CPU =>
        {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem}) result.shell
      exact eq.trans (by cases s; rfl)
    · intro r h
      have n6 : r ≠ 6#5 := by rintro rfl; contradiction
      have n7 : r ≠ 7#5 := by rintro rfl; contradiction
      have n8 : r ≠ 8#5 := by rintro rfl; contradiction
      have n9 : r ≠ 9#5 := by rintro rfl; contradiction
      rw [result.saved r h]
      simp [c, shiftedRegisters, b, loadedNextRange, a, countedRange, State.setPC, State.setPState,
        State.setMem, State.writeReg64, RegFile.read, RegFile.write, n6, n7, n8, n9]
    · intro q n allowed
      apply result.readGrants
      rw [mem]
      exact rangeReadPreserved _ _ _ _ _ _ allowed

end Quic.CrxCompact.ARM64
