import Proofs.QuicDetectLossARM64Deadline
import Proofs.QuicDetectLossHistory

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def value (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)
def set (s : State) (r : BitVec 5) (v : Word) : State := s.writeReg64 (.gpr r) v
private def addr (base : Word) (k : Nat) : Word := instructionAddress base k
private def atPC (base : Word) (k : Nat) (s : State) : State := s.setPC (addr base k)

theorem loadAt (base : Word) (s : State) (r b : BitVec 5) (disp : Word)
    (readable : s.mem.canRead (value s b + disp) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr r) (.Offset (.gpr b) disp)) s =
      (set s r (s.mem.read64 (value s b + disp))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr b) + disp) 8 = true at readable
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, Memory.readSized, value, set, readable, State.writeReg]

private theorem subWord (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

/-- The scan's only temporary registers are x9 through x14. -/
def HistorySaved (s t : State) : Prop :=
  ∀ r : BitVec 5, r.toNat < 9 ∨ 14 < r.toNat → value t r = value s r

theorem HistorySaved.trans {s t u : State} (a : HistorySaved s t) (b : HistorySaved t u) :
    HistorySaved s u := fun r h => (b r h).trans (a r h)

/-- One nonempty history iteration advances exactly one 24-byte entry when
its timestamp strictly precedes the current newly lost endpoint. -/
theorem history_consume (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 103)
    (nonempty : value s 10 ≠ 0)
    (timeReadable : s.mem.canRead (value s 9 + 8) 8 = true)
    (infoReadable : s.mem.canRead (value s 9 + 16) 8 = true)
    (before : (s.mem.read64 (value s 9 + 8)).toNat < (value s 11).toNat) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 103) 4,
        .fetch (addr base 104) 4, .read (value s 9 + 8) 8,
        .fetch (addr base 105) 4, .fetch (addr base 106) 4,
        .fetch (addr base 107) 4, .read (value s 9 + 16) 8,
        .fetch (addr base 108) 4, .fetch (addr base 109) 4, .fetch (addr base 110) 4,
        .fetch (addr base 111) 4, .fetch (addr base 112) 4] t ∧
      t.pc = addr base 103 ∧ t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      value t 9 = value s 9 + 24 ∧ value t 10 = value s 10 - 1 ∧
      value t 11 = value s 11 ∧
      value t 12 = (if s.mem.read64 (value s 9 + 16) &&& 4 = 0
        then value s 12 else s.mem.read64 (value s 9 + 8)) ∧ HistorySaved s t := by
  let time := s.mem.read64 (value s 9 + 8)
  let info := s.mem.read64 (value s 9 + 16)
  let newest := if info &&& 4 = 0 then value s 12 else time
  let gate := Instr.cbz .W64 false (.gpr 10) 40
  let loadTime := Instr.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 9) 8)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 11) .LSL 0
  let stop := Instr.bCond .CS 28
  let loadInfo := Instr.ldr .W64 .X64 false (.gpr 14) (.Offset (.gpr 9) 16)
  let ack := Instr.logicalImm .W64 .ANDS .xzr (.gpr 14) 4
  let choose := Instr.condSelect .W64 .CSEL (.gpr 12) (.gpr 12) (.gpr 13) .EQ
  let advance := Instr.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false
  let decrement := Instr.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false
  let loop := Instr.b (-36)
  let a := atPC base 104 s
  let b := atPC base 105 (set a 13 time)
  let flags := (AddWithCarry64 time (~~~(value s 11)) true).2
  let c := atPC base 106 (b.setPState flags)
  let d := atPC base 107 c
  let e := atPC base 108 (set d 14 info)
  let f := (program base).evalInst ack e
  let g := atPC base 110 (set f 12 newest)
  let h := atPC base 111 (set g 9 (value s 9 + 24))
  let j := atPC base 112 (set h 10 (value s 10 - 1))
  let t := atPC base 103 j
  have e0 : (program base).evalInst gate s = a := by
    have n : s.readReg64 (.gpr 10#5) ≠ 0#64 := nonempty
    simp [gate, Program.evalInst, execInstWithSvc, a, value, n, State.readReg, State.advancePC,
      atPC, addr, State.setPC, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst loadTime a = b := by
    have readable : a.mem.canRead (value a 9 + 8) 8 = true := timeReadable
    rw [show (program base).evalInst loadTime a = (set a 13 (a.mem.read64 (value a 9 + 8))).advancePC
      from loadAt base a 13 9 8 readable]
    simp [set, value, b, a, atPC, addr, time, State.setPC, State.writeReg64, State.readReg64, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst compare b = c := by
    simp [compare, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, b, c, a, flags, value, set, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, State.setPState, RegFile.write, RegFile.read,
      atPC, addr, instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst stop c = d := by
    have carry : flags.c = false :=
      (comparisonCarry time (value s 11)).trans (decide_eq_false (Nat.not_le_of_gt before))
    simp [stop, Program.evalInst, execInstWithSvc, ConditionHolds, carry, c, d, atPC, addr,
      State.setPC, State.setPState, State.advancePC, instructionAddress, BitVec.add_assoc]
  have cursor : value d 9 = value s 9 := by
    simp [d, c, b, a, atPC, addr, value, set, State.setPC, State.setPState, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read]
  have e4 : (program base).evalInst loadInfo d = e := by
    have readable : d.mem.canRead (value d 9 + 16) 8 = true := by rw [cursor]; exact infoReadable
    rw [show (program base).evalInst loadInfo d = (set d 14 (d.mem.read64 (value d 9 + 16))).advancePC
      from loadAt base d 14 9 16 readable, cursor]
    simp [e, d, c, b, a, info, set, State.advancePC, State.setPC, State.writeReg64, State.setPState,
      atPC, addr, instructionAddress, BitVec.add_assoc]
  have fPC : f.pc = addr base 109 := by
    simp [f, ack, Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.writeReg64,
      State.setPState, State.setPC, State.advancePC, e, set, atPC, addr, instructionAddress,
      BitVec.add_assoc]
  have fMem : f.mem = s.mem := rfl
  have fRunning : f.status = .Running := running
  have e6 : (program base).evalInst choose f = g := by
    have acked : f.pstate.z = (info &&& 4 == 0) := by
      simp [f, ack, Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.writeReg,
        State.readReg64, State.writeReg64, State.setPState, State.setPC, State.advancePC,
        e, set, atPC, RegFile.write, RegFile.read]
    have prev : value f 12 = value s 12 := by
      simp [f, ack, Program.evalInst, execInstWithSvc, evalLogical, e, d, c, b, a, value, set, atPC,
        State.setPState, State.setPC, State.advancePC, State.readReg, State.writeReg,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have selectedTime : value f 13 = time := by
      simp [f, ack, Program.evalInst, execInstWithSvc, evalLogical, e, d, c, b, a, value, set, atPC,
        State.setPState, State.setPC, State.advancePC, State.readReg, State.writeReg,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have effect : (program base).evalInst choose f =
        (set f 12 (if f.pstate.z then value f 12 else value f 13)).advancePC := by
      simp [choose, Program.evalInst, execInstWithSvc, ConditionHolds, State.readReg,
        State.writeReg, set, value]
    rw [effect, acked, prev, selectedTime]
    simp [newest, g, atPC, State.advancePC, State.setPC, set, fPC, addr,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have fReg (r : BitVec 5) (h13 : r ≠ 13#5) (h14 : r ≠ 14#5) : value f r = value s r := by
    simp [f, ack, Program.evalInst, execInstWithSvc, evalLogical, a, b, c, d, e, value, set, atPC,
      State.setPC, State.setPState, State.advancePC, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, RegFile.write, RegFile.read, h13, h14]
  have e7 : (program base).evalInst advance g = h := by
    have gValue : value g 9 = value s 9 := by
      have first := fReg 9 (by decide) (by decide)
      simpa [g, atPC, value, set, State.setPC, State.readReg64, State.writeReg64,
        RegFile.write, RegFile.read] using first
    change ((set g 9 (AddWithCarry64 (value g 9) 24 false).1).advancePC) = h
    rw [noCarryAdd, gValue]
    simp [g, h, atPC, addr, set, State.advancePC, State.setPC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have e8 : (program base).evalInst decrement h = j := by
    have hValue : value h 10 = value s 10 := by
      have first := fReg 10 (by decide) (by decide)
      simpa [h, g, atPC, value, set, State.setPC, State.readReg64, State.writeReg64,
        RegFile.write, RegFile.read] using first
    change ((set h 10 (AddWithCarry64 (value h 10) (~~~1#64) true).1).advancePC) = j
    rw [subWord, hValue]
    simp [h, j, atPC, addr, set, State.advancePC, State.setPC, State.writeReg64,
      instructionAddress, BitVec.add_assoc]
  have e9 : (program base).evalInst loop j = t := by
    simp [loop, Program.evalInst, execInstWithSvc, j, t, atPC, addr, State.setPC, set,
      State.writeReg64, instructionAddress, BitVec.add_assoc]
  have t9 := stepAt base j t t ⟨112, by decide⟩ loop image running rfl (by decide +kernel) e9 (.done t)
  have t8 := stepAt base h j t ⟨111, by decide⟩ decrement image running rfl (by decide +kernel) e8 t9
  have t7 := stepAt base g h t ⟨110, by decide⟩ advance image running rfl (by decide +kernel) e7 t8
  have t6 := stepAt base f g t ⟨109, by decide⟩ choose (fMem.symm ▸ image) fRunning fPC
    (by decide +kernel) e6 t7
  have t5 := stepAt base e f t ⟨108, by decide⟩ ack image running rfl (by decide +kernel) rfl t6
  have t4 := stepAt base d e t ⟨107, by decide⟩ loadInfo image running rfl (by decide +kernel) e4 t5
  have t3 := stepAt base c d t ⟨106, by decide⟩ stop image running rfl (by decide +kernel) e3 t4
  have t2 := stepAt base b c t ⟨105, by decide⟩ compare image running rfl (by decide +kernel) e2 t3
  have t1 := stepAt base a b t ⟨104, by decide⟩ loadTime image running rfl (by decide +kernel) e1 t2
  have t0 := stepAt base s a t ⟨103, by decide⟩ gate image running pc (by decide +kernel) e0 t1
  refine ⟨t, ?_, rfl, rfl, running, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have loadAddress : d.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) := cursor
    simpa [observe, gate, loadTime, compare, stop, loadInfo, ack, choose, advance, decrement,
      loop, pc, fPC, loadAddress, a, b, c, d, e, g, h, j, atPC] using t0
  · simp [t, j, h, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  · simp [t, j, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  · have unchanged := fReg 11 (by decide) (by decide)
    simpa [t, j, h, g, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read] using unchanged
  · simp [t, j, h, g, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, newest, time, info]

  · intro r outside
    have neq (n : BitVec 5) (lo : 9 ≤ n.toNat) (hi : n.toNat ≤ 14) : r ≠ n := by
      intro h
      rw [h] at outside
      omega
    have other := fReg r (neq 13#5 (by decide) (by decide)) (neq 14#5 (by decide) (by decide))
    simpa [t, j, h, g, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, neq 9#5 (by decide) (by decide), neq 10#5 (by decide) (by decide),
      neq 12#5 (by decide) (by decide)] using other

/-- The linked history loop stops without consuming the first row whose
send timestamp is at or beyond the current endpoint. -/
theorem history_stop (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 103)
    (readable : value s 10 ≠ 0 → s.mem.canRead (value s 9 + 8) 8 = true)
    (finished : value s 10 = 0 ∨ (value s 11).toNat ≤ (s.mem.read64 (value s 9 + 8)).toNat) :
    ∃ t, Fetched (program base) s
      ([.fetch (addr base 103) 4] ++ if value s 10 = 0 then [] else
        [.fetch (addr base 104) 4, .read (value s 9 + 8) 8,
          .fetch (addr base 105) 4, .fetch (addr base 106) 4]) t ∧
      t.pc = addr base 113 ∧ t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      value t 9 = value s 9 ∧ value t 10 = value s 10 ∧
      value t 11 = value s 11 ∧ value t 12 = value s 12 ∧ HistorySaved s t := by
  let gate := Instr.cbz .W64 false (.gpr 10) 40
  by_cases empty : value s 10 = 0
  · let t := atPC base 113 s
    have e0 : (program base).evalInst gate s = t := by
      have n : s.readReg64 (.gpr 10#5) = 0#64 := empty
      simp [gate, Program.evalInst, execInstWithSvc, t, value, n, State.readReg, State.advancePC,
        atPC, addr, State.setPC, pc, instructionAddress, BitVec.add_assoc]
    have run := stepAt base s t t ⟨103, by decide⟩ gate image running pc (by decide +kernel) e0 (.done t)
    refine ⟨t, ?_, rfl, rfl, running, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    simpa only [if_pos empty, observe, gate, pc] using run
  · let time := s.mem.read64 (value s 9 + 8)
    let loadTime := Instr.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 9) 8)
    let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 11) .LSL 0
    let stop := Instr.bCond .CS 28
    let a := atPC base 104 s
    let b := atPC base 105 (set a 13 time)
    let flags := (AddWithCarry64 time (~~~(value s 11)) true).2
    let c := atPC base 106 (b.setPState flags)
    let t := atPC base 113 c
    have e0 : (program base).evalInst gate s = a := by
      have n : s.readReg64 (.gpr 10#5) ≠ 0#64 := empty
      simp [gate, Program.evalInst, execInstWithSvc, a, value, n, State.readReg, State.advancePC,
        atPC, addr, State.setPC, pc, instructionAddress, BitVec.add_assoc]
    have e1 : (program base).evalInst loadTime a = b := by
      have allowed : a.mem.canRead (value a 9 + 8) 8 = true := readable empty
      rw [show (program base).evalInst loadTime a = (set a 13 (a.mem.read64 (value a 9 + 8))).advancePC
        from loadAt base a 13 9 8 allowed]
      simp [set, value, b, a, atPC, addr, time, State.setPC, State.writeReg64, State.readReg64, State.advancePC,
        instructionAddress, BitVec.add_assoc]
    have e2 : (program base).evalInst compare b = c := by
      simp [compare, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, b, c, a, flags, value, set, State.advancePC, State.setPC,
        State.writeReg64, State.readReg64, State.setPState, RegFile.write, RegFile.read,
        atPC, addr, instructionAddress, BitVec.add_assoc]
    have e3 : (program base).evalInst stop c = t := by
      have carry : flags.c = true :=
        (comparisonCarry time (value s 11)).trans (decide_eq_true (finished.resolve_left empty))
      simp [stop, Program.evalInst, execInstWithSvc, ConditionHolds, carry, c, t, atPC, addr,
        State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    have t3 := stepAt base c t t ⟨106, by decide⟩ stop image running rfl (by decide +kernel) e3 (.done t)
    have t2 := stepAt base b c t ⟨105, by decide⟩ compare image running rfl (by decide +kernel) e2 t3
    have t1 := stepAt base a b t ⟨104, by decide⟩ loadTime image running rfl (by decide +kernel) e1 t2
    have t0 := stepAt base s a t ⟨103, by decide⟩ gate image running pc (by decide +kernel) e0 t1
    refine ⟨t, ?_, rfl, rfl, running, rfl, ?_, ?_, ?_, ?_⟩
    · rw [if_neg empty]
      simpa [observe, gate, loadTime, compare, stop, pc, a, b, c, atPC, value,
        State.setPC, State.readReg64] using t0
    all_goals
      simp [t, c, b, a, atPC, set, value, State.setPState, State.setPC, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]

    · intro r outside
      have other : r ≠ 13#5 := by intro eq; rw [eq] at outside; exact (by decide : ¬ ((13#5).toNat < 9 ∨ 14 < (13#5).toNat)) outside
      simp [t, c, b, a, atPC, set, value, State.setPState, State.setPC, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read, other]

/-- A read-only chronological history suffix. Packet number and space bits are
irrelevant to the detector's open-interval ACK test. -/
def HistoryWords (m : Memory) (cursor : Word) : List HistoryEntry → Prop
  | [] => True
  | row :: rest =>
    m.canRead (cursor + 8) 8 = true ∧
    m.canRead (cursor + 16) 8 = true ∧
    (m.read64 (cursor + 8)).toNat = row.timeSent ∧
    ((m.read64 (cursor + 16) &&& 4 = 0) ↔ row.acknowledged = false) ∧
    HistoryWords m (cursor + 24) rest

private def historyCheckTrace (base cursor : Word) : List MachineEvent :=
  [.fetch (addr base 103) 4, .fetch (addr base 104) 4, .read (cursor + 8) 8,
    .fetch (addr base 105) 4, .fetch (addr base 106) 4]

private def historyConsumeTrace (base cursor : Word) : List MachineEvent :=
  historyCheckTrace base cursor ++
    [.fetch (addr base 107) 4, .read (cursor + 16) 8,
      .fetch (addr base 108) 4, .fetch (addr base 109) 4, .fetch (addr base 110) 4,
      .fetch (addr base 111) 4, .fetch (addr base 112) 4]

def historyTrace (base : Word) (endTime : Nat) (cursor : Word) : List HistoryEntry → List MachineEvent
  | [] => [.fetch (addr base 103) 4]
  | row :: rest =>
      if row.timeSent < endTime then
        historyConsumeTrace base cursor ++ historyTrace base endTime (cursor + 24) rest
      else historyCheckTrace base cursor

theorem fetchedAppend (base : Word) (a b c : State) (initialEvents suffix : List MachineEvent)
    (visited : Fetched (program base) a initialEvents b) (rest : Fetched (program base) b suffix c) :
    Fetched (program base) a (initialEvents ++ suffix) c := by
  induction visited with
  | done => exact rest
  | next active fetch _ ih =>
    rw [List.append_assoc]
    exact .next active fetch (ih rest)

/-- The entire linked ARM64 history loop consumes exactly the strict prefix,
with an exact finite trace, unchanged RAM, and the last ACKed timestamp among
the consumed rows. -/
theorem history_scan (base : Word) (s : State) (rows : List HistoryEntry)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 103)
    (words : HistoryWords s.mem (value s 9) rows)
    (capacity : rows.length < 2^64)
    (count : value s 10 = BitVec.ofNat 64 rows.length) :
    let early := fun row : HistoryEntry => decide (row.timeSent < (value s 11).toNat)
    let spent := rows.takeWhile early
    ∃ t, Fetched (program base) s (historyTrace base (value s 11).toNat (value s 9) rows) t ∧
      t.pc = addr base 113 ∧ t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      value t 9 = value s 9 + BitVec.ofNat 64 (24 * spent.length) ∧
      value t 10 = BitVec.ofNat 64 (rows.dropWhile early).length ∧ value t 11 = value s 11 ∧
      (value t 12).toNat = scanNewestAck spent (value s 12).toNat ∧ HistorySaved s t := by
  induction rows generalizing s with
  | nil =>
    have empty : value s 10 = 0 := count
    obtain ⟨t, trace, pc, mem, live, sp, cursor, left, endpoint, barrier, saved⟩ :=
      history_stop base s image running pc (fun h => (h empty).elim) (Or.inl empty)
    rw [if_pos empty] at trace
    refine ⟨t, trace, pc, mem, live, sp, ?_, left.trans count, endpoint, ?_, saved⟩
    · simpa using cursor
    · exact congrArg BitVec.toNat barrier
  | cons row rest ih =>
    have nonempty : value s 10 ≠ 0 := by
      intro zero
      rw [count] at zero
      have eq := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt capacity] at eq
      exact Nat.noConfusion eq
    obtain ⟨timeRead, infoRead, timeWord, infoWord, tailWords⟩ := words
    by_cases before : row.timeSent < (value s 11).toNat
    · obtain ⟨u, step, uPC, mem, active, sp, cursor, remaining, endpoint, barrier, saved⟩ :=
        history_consume base s image running pc nonempty timeRead infoRead (timeWord.symm ▸ before)
      have bound : rest.length < 2^64 := by simp only [List.length_cons] at capacity; omega
      have remaining' : value u 10 = BitVec.ofNat 64 rest.length := by
        rw [remaining, count, List.length_cons, BitVec.ofNat_add]
        change BitVec.ofNat 64 rest.length + 1#64 - 1 = _
        bv_omega
      have encoded : HistoryWords u.mem (value u 9) rest := by rwa [mem, cursor]
      obtain ⟨t, tail, done, mem', running', sp', cursor', left, endpoint', barrier', saved'⟩ :=
        ih u (mem.symm ▸ image) active uPC encoded bound remaining'
      have seed : (value u 12).toNat =
          if row.acknowledged then row.timeSent else (value s 12).toNat := by
        rw [barrier]
        cases acked : row.acknowledged
        · have clear := infoWord.2 acked
          rw [if_pos clear]
          rfl
        · have set := mt infoWord.1 (by rw [acked]; decide : ¬row.acknowledged = false)
          rw [if_neg set, timeWord]
          rfl
      refine ⟨t, ?_, done, mem'.trans mem, running', sp'.trans sp, ?_, ?_,
        endpoint'.trans endpoint, ?_, saved.trans saved'⟩
      · have initialRun : Fetched (program base) s (historyConsumeTrace base (value s 9)) u := step
        have suffix : Fetched (program base) u (historyTrace base (value s 11).toNat (value s 9 + 24) rest) t := by
          rw [cursor, endpoint] at tail
          exact tail
        simpa only [historyTrace, if_pos before] using fetchedAppend base s u t _ _ initialRun suffix
      · rw [cursor', cursor, endpoint]
        simp only [List.takeWhile_cons, decide_eq_true_eq, before, if_true, List.length_cons,
          Nat.mul_succ, BitVec.ofNat_add]
        bv_omega
      · simpa only [List.dropWhile_cons, decide_eq_true_eq, before, if_true, endpoint] using left
      · rw [barrier', endpoint, seed]
        simp only [List.takeWhile_cons, decide_eq_true_eq, before, if_true, scanNewestAck,
          List.foldl_cons]
    · obtain ⟨t, trace, done, mem, active, sp, cursor, left, endpoint, barrier, saved⟩ :=
        history_stop base s image running pc (fun _ => timeRead)
          (Or.inr (timeWord.symm ▸ Nat.le_of_not_gt before))
      rw [if_neg nonempty] at trace
      refine ⟨t, ?_, done, mem, active, sp, ?_, ?_, endpoint, ?_, saved⟩
      · simpa only [historyTrace, if_neg before] using trace
      · rw [cursor, List.takeWhile_cons]
        simp only [decide_eq_true_eq, before, if_false, List.length_nil, Nat.mul_zero]
        bv_omega
      · simpa only [List.dropWhile_cons, decide_eq_true_eq, before, if_false] using left.trans count
      · simpa only [List.takeWhile_cons, decide_eq_true_eq, before, if_false, scanNewestAck,
          List.foldl_nil] using congrArg BitVec.toNat barrier

def spanPairMemory (s : State) : Memory :=
  (s.mem.write64 (s.sp + 144) (value s 9)).write64 (s.sp + 152) (value s 11)

def spanCommitValue (s : State) : Word :=
  let old := (spanPairMemory s).read64 (s.sp + 160)
  let duration := value s 11 - value s 9
  if old.toNat < duration.toNat then duration else old

/-- The linked ARM64 span commit saves the two endpoints and updates the
largest span in the private stack frame. -/
theorem span_commit (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 121)
    (aligned : s.spAligned = true)
    (earliestWritable : s.mem.canWrite (s.sp + 144) 8 = true)
    (latestWritable : s.mem.canWrite (s.sp + 152) 8 = true)
    (imageAfterPair : HasImage base (spanPairMemory s))
    (spanReadable : (spanPairMemory s).canRead (s.sp + 160) 8 = true)
    (spanWritable : (spanPairMemory s).canWrite (s.sp + 160) 8 = true)
    (ordered : (value s 9).toNat ≤ (value s 11).toNat) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 121) 4, .write (s.sp + 144) 16,
        .fetch (addr base 122) 4,
        .fetch (addr base 123) 4, .read (s.sp + 160) 8,
        .fetch (addr base 124) 4, .fetch (addr base 125) 4,
        .fetch (addr base 126) 4, .write (s.sp + 160) 8] t ∧
      t.pc = addr base 127 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = (spanPairMemory s).write64 (s.sp + 160) (spanCommitValue s) ∧
      (spanCommitValue s).toNat = max ((spanPairMemory s).read64 (s.sp + 160)).toNat
        ((value s 11).toNat - (value s 9).toNat) ∧ HistorySaved s t := by
  let old := (spanPairMemory s).read64 (s.sp + 160)
  let duration := value s 11 - value s 9
  let a := atPC base 122 (s.setMem (spanPairMemory s))
  let b := atPC base 123 (set a 11 duration)
  let c := atPC base 124 (set b 10 old)
  let flags := (AddWithCarry64 duration (~~~old) true).2
  let d := atPC base 125 (c.setPState flags)
  let e := atPC base 126 (set d 10 (spanCommitValue s))
  let t := atPC base 127 (e.setMem ((spanPairMemory s).write64 (s.sp + 160) (spanCommitValue s)))
  let savePair := Instr.stp .W64 (.gpr 9) (.gpr 11) (.Offset .sp 144)
  let subtract := Instr.addSubShift .W64 .SUB (.gpr 11) (.gpr 11) (.gpr 9) .LSL 0
  let loadSpan := Instr.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 160)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 10) .LSL 0
  let select := Instr.condSelect .W64 .CSEL (.gpr 10) (.gpr 11) (.gpr 10) .HI
  let save := Instr.str .X64 (.gpr 10) (.Offset .sp 160)
  have e0 : (program base).evalInst savePair s = a := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canWrite (s.sp + 144) 8 && s.mem.canWrite (s.sp + 144 + 8) 8)
      then _ else _) = _
    have sum : s.sp + 144 + 8 = s.sp + 152 := by bv_omega
    rw [sum, earliestWritable, latestWritable]
    simp [a, atPC, addr, spanPairMemory, value, State.setPC, State.setMem, State.advancePC, State.readReg64, Memory.writeSized,
      pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst subtract a = b := by
    have effect : (program base).evalInst subtract a =
        (set a 11 (AddWithCarry64 (value s 11) (~~~(value s 9)) true).1).advancePC := by
      simp [subtract, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
        State.readReg, State.writeReg, set, a, atPC, State.setPC, State.setMem, State.writeReg64,
        State.readReg64, value]
    rw [effect, subWord]
    simp [b, a, atPC, addr, set, State.setPC, State.setMem, State.writeReg64, State.advancePC,
      duration, instructionAddress, BitVec.add_assoc]
  have e2 : (program base).evalInst loadSpan b = c := by
    change (if !b.spAligned then _ else _) = _
    rw [show b.spAligned = true from aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(b.mem.canRead (b.sp + 160) 8) then _ else _) = _
    rw [show b.mem.canRead (b.sp + 160) 8 = true from spanReadable]
    simp [c, b, a, atPC, addr, old, set, State.setPC, State.setMem, State.writeReg64,
      State.advancePC, State.readReg64, State.writeReg, Memory.readSized, instructionAddress, BitVec.add_assoc]
  have e3 : (program base).evalInst compare c = d := by
    simp [compare, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, c, d, a, b, flags, value, set, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, State.setMem, State.setPState, RegFile.write, RegFile.read,
      atPC, addr, instructionAddress, BitVec.add_assoc]
  have e4 : (program base).evalInst select d = e := by
    have carry : d.pstate.c = decide (old.toNat ≤ duration.toNat) := comparisonCarry _ _
    have zero : d.pstate.z = (duration == old) := by
      have same : ∀ x y : Word, (AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
        intro x y
        let z := (AddWithCarry64 x (~~~y) true).1
        change (z == 0#64) = (x == y)
        rw [show z = x - y from subWord x y]
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        bv_omega
      exact same _ _
    have condition : ConditionHolds .HI d.pstate = decide (old.toNat < duration.toNat) := by
      change (d.pstate.c && !d.pstate.z) = _
      rw [carry, zero]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne]
      rw [ne_eq, BitVec.toNat_eq (x := duration)]
      omega
    have readDuration : value d 11 = duration := by
      simp [d, c, b, a, value, set, atPC, State.setPC, State.setMem, State.setPState,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have readOld : value d 10 = old := by
      simp [d, c, b, a, value, set, atPC, State.setPC, State.setMem, State.setPState,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    have move : (program base).evalInst select d =
        (set d 10 (if ConditionHolds .HI d.pstate then value d 11 else value d 10)).advancePC := by
      simp [select, Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, set, value]
    rw [move, condition, readDuration, readOld]
    simp [e, d, atPC, addr, spanCommitValue, old, duration, set, State.advancePC, State.setPC,
      State.setPState, State.writeReg64, instructionAddress, BitVec.add_assoc]
  have e5 : (program base).evalInst save e = t := by
    change (if !e.spAligned then _ else _) = _
    rw [show e.spAligned = true from aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(e.mem.canWrite (e.sp + 160) 8) then _ else _) = _
    rw [show e.mem.canWrite (e.sp + 160) 8 = true from spanWritable]
    have saved : value e 10 = spanCommitValue s := by
      simp [e, value, set, atPC, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    change (e.setMem (e.mem.write64 (e.sp + 160) (value e 10))).advancePC = t
    rw [saved]
    simp [t, e, d, c, b, a, atPC, addr, State.setPC, State.setMem, State.advancePC,
      State.setPState, set, State.writeReg64, instructionAddress, BitVec.add_assoc]
  have t5 := stepAt base e t t ⟨126, by decide⟩ save imageAfterPair running rfl
    (by decide +kernel) e5 (.done t)
  have t4 := stepAt base d e t ⟨125, by decide⟩ select imageAfterPair running rfl
    (by decide +kernel) e4 t5
  have t3 := stepAt base c d t ⟨124, by decide⟩ compare imageAfterPair running rfl
    (by decide +kernel) e3 t4
  have t2 := stepAt base b c t ⟨123, by decide⟩ loadSpan imageAfterPair running rfl
    (by decide +kernel) e2 t3
  have t1 := stepAt base a b t ⟨122, by decide⟩ subtract imageAfterPair running rfl
    (by decide +kernel) e1 t2
  have t0 := stepAt base s a t ⟨121, by decide⟩ savePair image running pc
    (by decide +kernel) e0 t1
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
  · simpa [observe, savePair, subtract, loadSpan, compare, select, save, pc, a, b, c, d, e,
      atPC, set, State.setPC, State.setMem, State.setPState, State.writeReg64, State.readReg64] using t0
  · have diff : duration.toNat = (value s 11).toNat - (value s 9).toNat :=
      BitVec.toNat_sub_of_le ordered
    change (if old.toNat < duration.toNat then duration else old).toNat =
      max old.toNat ((value s 11).toNat - (value s 9).toNat)
    rw [← diff]
    split <;> omega

  · intro r outside
    have neq (n : BitVec 5) (lo : 9 ≤ n.toNat) (hi : n.toNat ≤ 14) : r ≠ n := by
      intro same
      rw [same] at outside
      omega
    simp [t, e, d, c, b, a, atPC, set, value, State.setMem, State.setPState, State.setPC,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read,
      neq 10#5 (by decide) (by decide), neq 11#5 (by decide) (by decide)]

def historyPairMemory (s : State) : Memory :=
  (s.mem.write64 (s.sp + 128) (value s 9)).write64 (s.sp + 136) (value s 10)

private theorem loadStack (base : Word) (s : State) (r : BitVec 5) (disp : Word)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + disp) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr r) (.Offset .sp disp)) s =
      (set s r (s.mem.read64 (s.sp + disp))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canRead (s.sp + disp) 8) then _ else _) = _
  rw [readable]
  rfl

private theorem zeroGateTaken (base : Word) (s : State) (r : BitVec 5) (i : Nat)
    (pc : s.pc = addr base i) (zero : s.readReg64 (.gpr r) = 0#64) :
    (program base).evalInst (.cbz .W64 false (.gpr r) 20) s =
      s.setPC (addr base i + 20) := by
  simp [Program.evalInst, execInstWithSvc, zero, State.readReg, State.setPC, pc]

private theorem zeroGateFallthrough (base : Word) (s : State) (r : BitVec 5)
    (nonzero : s.readReg64 (.gpr r) ≠ 0#64) :
    (program base).evalInst (.cbz .W64 false (.gpr r) 20) s = s.advancePC := by
  simp [Program.evalInst, execInstWithSvc, nonzero, State.readReg]

def spanSelection (prior previous current crossed : Word) : Word :=
  if prior = 0 then current
  else if crossed = 0 then prior
  else if crossed = previous then previous
  else current

def spanSelectTrace (base stack prior previous crossed : Word) : List MachineEvent :=
  [.fetch (addr base 113) 4, .write (stack + 128) 16,
    .fetch (addr base 114) 4, .read (stack + 144) 8, .fetch (addr base 115) 4] ++
    if prior = 0 then [.fetch (addr base 120) 4] else
      [.fetch (addr base 116) 4] ++ if crossed = 0 then [] else
        [.fetch (addr base 117) 4, .read (stack + 152) 8,
          .fetch (addr base 118) 4, .fetch (addr base 119) 4] ++
        if crossed = previous then [] else [.fetch (addr base 120) 4]

/-- The linked ARM64 handoff saves the unread history cursor and selects the
earliest endpoint with the exact same-time ACK rule. -/
theorem span_select (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 113)
    (aligned : s.spAligned = true)
    (cursorWritable : s.mem.canWrite (s.sp + 128) 8 = true)
    (countWritable : s.mem.canWrite (s.sp + 136) 8 = true)
    (imageAfterPair : HasImage base (historyPairMemory s))
    (earliestReadable : (historyPairMemory s).canRead (s.sp + 144) 8 = true)
    (previousReadable : (historyPairMemory s).canRead (s.sp + 152) 8 = true) :
    let prior := (historyPairMemory s).read64 (s.sp + 144)
    let previous := (historyPairMemory s).read64 (s.sp + 152)
    let crossed := value s 12
    ∃ t, Fetched (program base) s (spanSelectTrace base s.sp prior previous crossed) t ∧
      t.pc = addr base 121 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = historyPairMemory s ∧ value t 11 = value s 11 ∧
      value t 9 = spanSelection prior previous (value s 11) crossed ∧ HistorySaved s t := by
  let prior := (historyPairMemory s).read64 (s.sp + 144)
  let previous := (historyPairMemory s).read64 (s.sp + 152)
  let crossed := value s 12
  let a := atPC base 114 (s.setMem (historyPairMemory s))
  let b := atPC base 115 (set a 9 prior)
  let savePair := Instr.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 128)
  let loadPrior := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 144)
  let priorGate := Instr.cbz .W64 false (.gpr 9) 20
  let crossGate := Instr.cbz .W64 false (.gpr 12) 20
  let loadPrevious := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 152)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 9) .LSL 0
  let tieGate := Instr.bCond .EQ 8
  let startNew := Instr.logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 11) .LSL 0
  have e0 : (program base).evalInst savePair s = a := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canWrite (s.sp + 128) 8 && s.mem.canWrite (s.sp + 128 + 8) 8)
      then _ else _) = _
    have sum : s.sp + 128 + 8 = s.sp + 136 := by bv_omega
    rw [sum, cursorWritable, countWritable]
    simp [a, atPC, addr, historyPairMemory, value, State.setPC, State.setMem, State.advancePC,
      State.readReg64, Memory.writeSized, pc, instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst loadPrior a = b := by
    have effect := loadStack base a 9 144 (show a.spAligned = true from aligned) earliestReadable
    change (program base).evalInst loadPrior a = _ at effect
    rw [effect]
    simp [a, b, atPC, addr, set, prior, State.setPC, State.setMem, State.writeReg64,
      State.advancePC, instructionAddress, BitVec.add_assoc]
  have traceStart {t : State} {rest : List MachineEvent}
      (suffix : Fetched (program base) b rest t) :
      Fetched (program base) s
        ([.fetch (addr base 113) 4, .write (s.sp + 128) 16,
          .fetch (addr base 114) 4, .read (s.sp + 144) 8] ++ rest) t := by
    have t1 := stepAt base a b t ⟨114, by decide⟩ loadPrior imageAfterPair running rfl
      (by decide +kernel) e1 suffix
    have t0 := stepAt base s a t ⟨113, by decide⟩ savePair image running pc
      (by decide +kernel) e0 t1
    simpa [observe, savePair, loadPrior, pc, a, atPC, State.setPC, State.setMem, State.readReg64] using t0
  have chooseCurrent (u : State) (uPC : u.pc = addr base 120)
      (uImage : HasImage base u.mem) (uRunning : u.status = .Running) :
      Fetched (program base) u [.fetch (addr base 120) 4]
        (atPC base 121 (set u 9 (value u 11))) := by
    let t := atPC base 121 (set u 9 (value u 11))
    have effect : (program base).evalInst startNew u = t := by
      simp [startNew, Program.evalInst, execInstWithSvc, evalLogical, shiftVal, shift64,
        State.readReg, State.writeReg, set, value, t, atPC, addr, State.setPC, State.writeReg64,
        State.advancePC, State.readReg64, uPC, instructionAddress, BitVec.add_assoc]
    have fetched := stepAt base u t t ⟨120, by decide⟩ startNew uImage uRunning uPC
      (by decide +kernel) effect (.done t)
    simpa only [observe, startNew, uPC] using fetched
  have not9 (r : BitVec 5) (outside : r.toNat < 9 ∨ 14 < r.toNat) : r ≠ 9#5 := by
    intro eq
    rw [eq] at outside
    exact (by decide : ¬ ((9#5).toNat < 9 ∨ 14 < (9#5).toNat)) outside
  by_cases empty : prior = 0
  · let c := atPC base 120 b
    let t := atPC base 121 (set c 9 (value c 11))
    have e2 : (program base).evalInst priorGate b = c := by
      have zero : b.readReg64 (.gpr 9#5) = 0#64 := by
        simp [b, set, atPC, State.writeReg64, State.readReg64, State.setPC, RegFile.write,
          RegFile.read, empty]
      rw [show (program base).evalInst priorGate b = _ from zeroGateTaken base b _ 115 rfl zero]
      simp [b, c, atPC, addr, State.setPC, State.advancePC, instructionAddress, BitVec.add_assoc]
    have last := chooseCurrent c rfl imageAfterPair running
    have first := stepAt base b c t ⟨115, by decide⟩ priorGate imageAfterPair running rfl
      (by decide +kernel) e2 last
    have run := traceStart first
    refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_, ?_⟩
    · change Fetched (program base) s (spanSelectTrace base s.sp prior previous crossed) t
      unfold spanSelectTrace
      rw [if_pos empty]
      simpa only [observe, priorGate, show b.pc = addr base 115 from rfl] using run
    · simp [t, c, b, a, atPC, set, value, State.setPC, State.setMem, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]
    · change value t 9 = spanSelection prior previous (value s 11) crossed
      unfold spanSelection
      rw [if_pos empty]
      simp [t, c, b, a, atPC, set, value, State.setPC, State.setMem,
        State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
    · intro r outside
      simp [t, c, b, a, atPC, set, value, State.setPC, State.setMem, State.setPState,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, not9 r outside]
  · let c := atPC base 116 b
    have e2 : (program base).evalInst priorGate b = c := by
      have nonzero : b.readReg64 (.gpr 9#5) ≠ 0#64 := by
        simpa [b, set, atPC, State.writeReg64, State.readReg64, State.setPC, RegFile.write,
          RegFile.read] using empty
      rw [show (program base).evalInst priorGate b = _ from zeroGateFallthrough base b _ nonzero]
      simp [b, c, atPC, addr, State.setPC, State.advancePC, instructionAddress, BitVec.add_assoc]
    have carryStart {t : State} {rest : List MachineEvent}
        (suffix : Fetched (program base) c rest t) :
        Fetched (program base) b (.fetch (addr base 115) 4 :: rest) t := by
      have run := stepAt base b c t ⟨115, by decide⟩ priorGate imageAfterPair running rfl
        (by decide +kernel) e2 suffix
      simpa only [observe, priorGate, show b.pc = addr base 115 from rfl] using run
    have crossedSame : c.readReg64 (.gpr 12#5) = crossed := by
      simp [c, b, a, crossed, atPC, set, value, State.setPC, State.setMem, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]
    by_cases clear : crossed = 0
    · let t := atPC base 121 c
      have e3 : (program base).evalInst crossGate c = t := by
        have zero : c.readReg64 (.gpr 12#5) = 0#64 := crossedSame.trans clear
        rw [show (program base).evalInst crossGate c = _ from zeroGateTaken base c _ 116 rfl zero]
        simp [c, t, atPC, addr, State.setPC, State.advancePC, instructionAddress, BitVec.add_assoc]
      have last := stepAt base c t t ⟨116, by decide⟩ crossGate imageAfterPair running rfl
        (by decide +kernel) e3 (.done t)
      have run := traceStart (carryStart last)
      refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_, ?_⟩
      · change Fetched (program base) s (spanSelectTrace base s.sp prior previous crossed) t
        unfold spanSelectTrace
        rw [if_neg empty, if_pos clear]
        simpa only [observe, crossGate, show c.pc = addr base 116 from rfl] using run
      · simp [t, c, b, a, atPC, set, value, State.setPC, State.setMem, State.writeReg64,
          State.readReg64, RegFile.write, RegFile.read]
      · change value t 9 = spanSelection prior previous (value s 11) crossed
        unfold spanSelection
        rw [if_neg empty, if_pos clear]
        simp [t, c, b, atPC, set, value, State.setPC,
          State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
      · intro r outside
        simp [t, c, b, a, atPC, set, value, State.setPC, State.setMem, State.setPState,
          State.readReg64, State.writeReg64, RegFile.read, RegFile.write, not9 r outside]
    · let d := atPC base 117 c
      let e := atPC base 118 (set d 9 previous)
      let flags := (AddWithCarry64 crossed (~~~previous) true).2
      let f := atPC base 119 (e.setPState flags)
      have e3 : (program base).evalInst crossGate c = d := by
        have nonzero : c.readReg64 (.gpr 12#5) ≠ 0#64 := crossedSame ▸ clear
        rw [show (program base).evalInst crossGate c = _ from zeroGateFallthrough base c _ nonzero]
        simp [c, d, atPC, addr, State.setPC, State.advancePC, instructionAddress, BitVec.add_assoc]
      have e4 : (program base).evalInst loadPrevious d = e := by
        have effect := loadStack base d 9 152 (show d.spAligned = true from aligned) previousReadable
        change (program base).evalInst loadPrevious d = _ at effect
        rw [effect]
        simp [d, e, c, b, a, atPC, addr, set, previous, State.setMem, State.setPC, State.writeReg64,
          State.advancePC, instructionAddress, BitVec.add_assoc]
      have e5 : (program base).evalInst compare e = f := by
        simp [compare, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
          State.readReg, State.writeReg, e, f, d, c, b, a, flags, crossed, value, set,
          State.advancePC, State.setPC, State.writeReg64, State.readReg64, State.setMem,
          State.setPState, RegFile.write, RegFile.read, atPC, addr, instructionAddress, BitVec.add_assoc]
      have finalStart {t : State} {rest : List MachineEvent}
          (suffix : Fetched (program base) f rest t) :
          Fetched (program base) s
            ([.fetch (addr base 113) 4, .write (s.sp + 128) 16,
              .fetch (addr base 114) 4, .read (s.sp + 144) 8, .fetch (addr base 115) 4,
              .fetch (addr base 116) 4, .fetch (addr base 117) 4, .read (s.sp + 152) 8,
              .fetch (addr base 118) 4] ++ rest) t := by
        have x5 := stepAt base e f t ⟨118, by decide⟩ compare imageAfterPair running rfl
          (by decide +kernel) e5 suffix
        have x4 := stepAt base d e t ⟨117, by decide⟩ loadPrevious imageAfterPair running rfl
          (by decide +kernel) e4 x5
        have x3 := stepAt base c d t ⟨116, by decide⟩ crossGate imageAfterPair running rfl
          (by decide +kernel) e3 x4
        have run := traceStart (carryStart x3)
        simpa [observe, crossGate, loadPrevious, compare, c, d, e, b, a, atPC, set,
          State.setPC, State.setMem, State.writeReg64, State.readReg64] using run
      have zero : flags.z = decide (crossed.toNat = previous.toNat) := comparisonZero _ _
      by_cases tied : crossed = previous
      · let t := atPC base 121 f
        have exit : (program base).evalInst tieGate f = t := by
          have yes : flags.z = true := zero.trans (decide_eq_true (congrArg BitVec.toNat tied))
          simp [tieGate, Program.evalInst, execInstWithSvc, ConditionHolds, yes,
            f, t, atPC, addr, State.setPState, State.setPC, instructionAddress, BitVec.add_assoc]
        have last := stepAt base f t t ⟨119, by decide⟩ tieGate imageAfterPair running rfl
          (by decide +kernel) exit (.done t)
        have run := finalStart last
        refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_, ?_⟩
        · change Fetched (program base) s (spanSelectTrace base s.sp prior previous crossed) t
          unfold spanSelectTrace
          rw [if_neg empty, if_neg clear, if_pos tied]
          simpa only [observe, tieGate, show f.pc = addr base 119 from rfl] using run
        · simp [t, f, e, d, c, b, a, atPC, set, value, State.setPC, State.setMem, State.setPState,
            State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
        · change value t 9 = spanSelection prior previous (value s 11) crossed
          unfold spanSelection
          rw [if_neg empty, if_neg clear, if_pos tied]
          simp [t, f, e,
            atPC, set, value, State.setPC, State.setPState, State.writeReg64, State.readReg64,
            RegFile.write, RegFile.read]
        · intro r outside
          simp [t, f, e, d, c, b, a, atPC, set, value, State.setPC, State.setMem, State.setPState,
            State.readReg64, State.writeReg64, RegFile.read, RegFile.write, not9 r outside]
      · let g := atPC base 120 f
        let t := atPC base 121 (set g 9 (value g 11))
        have exit : (program base).evalInst tieGate f = g := by
          have no : flags.z = false := zero.trans (decide_eq_false (fun h => tied (BitVec.eq_of_toNat_eq h)))
          simp [tieGate, Program.evalInst, execInstWithSvc, ConditionHolds, no,
            f, g, atPC, addr, State.setPState, State.setPC, State.advancePC, instructionAddress,
            BitVec.add_assoc]
        have last := chooseCurrent g rfl imageAfterPair running
        have branch := stepAt base f g t ⟨119, by decide⟩ tieGate imageAfterPair running rfl
          (by decide +kernel) exit last
        have run := finalStart branch
        refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_, ?_⟩
        · change Fetched (program base) s (spanSelectTrace base s.sp prior previous crossed) t
          unfold spanSelectTrace
          rw [if_neg empty, if_neg clear, if_neg tied]
          simpa only [observe, tieGate, show f.pc = addr base 119 from rfl] using run
        · simp [t, g, f, e, d, c, b, a, atPC, set, value, State.setPC, State.setMem,
            State.setPState, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
        · change value t 9 = spanSelection prior previous (value s 11) crossed
          unfold spanSelection
          rw [if_neg empty, if_neg clear, if_neg tied]
          simp [t, g, f, e, d, c, b, a,
            atPC, set, value, State.setPC, State.setMem, State.setPState, State.writeReg64,
            State.readReg64, RegFile.write, RegFile.read]

        · intro r outside
          simp [t, g, f, e, d, c, b, a, atPC, set, value, State.setPC, State.setMem, State.setPState,
            State.readReg64, State.writeReg64, RegFile.read, RegFile.write, not9 r outside]

/-- A history-loop iteration and the following endpoint update in the linked
ARM64 detector, through the next packet-processing instruction. -/
theorem history_span (base : Word) (s : State) (rows : List HistoryEntry)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 103) (aligned : s.spAligned = true)
    (words : HistoryWords s.mem (value s 9) rows)
    (capacity : rows.length < 2^64)
    (count : value s 10 = BitVec.ofNat 64 rows.length)
    (cursorWritable : s.mem.canWrite (s.sp + 128) 8 = true)
    (countWritable : s.mem.canWrite (s.sp + 136) 8 = true)
    (pairAccess : ∀ cursor remaining : Word,
      let m := (s.mem.write64 (s.sp + 128) cursor).write64 (s.sp + 136) remaining
      HasImage base m ∧ m.canRead (s.sp + 144) 8 = true ∧ m.canRead (s.sp + 152) 8 = true ∧
      m.canWrite (s.sp + 144) 8 = true ∧ m.canWrite (s.sp + 152) 8 = true ∧
      (m.read64 (s.sp + 144)).toNat ≤ (value s 11).toNat ∧
      (m.read64 (s.sp + 152)).toNat ≤ (value s 11).toNat)
    (spanAccess : ∀ cursor remaining earliest : Word,
      let m := (((s.mem.write64 (s.sp + 128) cursor).write64
        (s.sp + 136) remaining).write64 (s.sp + 144) earliest).write64 (s.sp + 152) (value s 11)
      HasImage base m ∧ m.canRead (s.sp + 160) 8 = true ∧ m.canWrite (s.sp + 160) 8 = true) :
    let early := fun row : HistoryEntry => decide (row.timeSent < (value s 11).toNat)
    let spent := rows.takeWhile early
    let cursor := value s 9 + BitVec.ofNat 64 (24 * spent.length)
    let remaining := BitVec.ofNat 64 (rows.dropWhile early).length
    let m := (s.mem.write64 (s.sp + 128) cursor).write64 (s.sp + 136) remaining
    let prior := m.read64 (s.sp + 144)
    let previous := m.read64 (s.sp + 152)
    let crossed := BitVec.ofNat 64 (scanNewestAck spent (value s 12).toNat)
    let earliest := spanSelection prior previous (value s 11) crossed
    let m' := (m.write64 (s.sp + 144) earliest).write64 (s.sp + 152) (value s 11)
    ∃ (t : State) (n : Word), Fetched (program base) s
      (historyTrace base (value s 11).toNat (value s 9) rows ++
        spanSelectTrace base s.sp prior previous crossed ++
        [.fetch (addr base 121) 4, .write (s.sp + 144) 16,
          .fetch (addr base 122) 4, .fetch (addr base 123) 4, .read (s.sp + 160) 8,
          .fetch (addr base 124) 4, .fetch (addr base 125) 4,
          .fetch (addr base 126) 4, .write (s.sp + 160) 8]) t ∧
      t.pc = addr base 127 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = m'.write64 (s.sp + 160) n ∧
      n.toNat = max (m'.read64 (s.sp + 160)).toNat ((value s 11).toNat - earliest.toNat) ∧ HistorySaved s t := by
  obtain ⟨a, scan, aPC, aMem, aRunning, aSP, cursor, remaining, current, ack, scanSaved⟩ :=
    history_scan base s rows image running pc words capacity count
  have cross : value a 12 = BitVec.ofNat 64
      (scanNewestAck (rows.takeWhile (fun row => decide (row.timeSent < (value s 11).toNat)))
        (value s 12).toNat) := by
    rw [← ack]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (value a 12).isLt]
  have aAligned : a.spAligned = true := by simpa [State.spAligned, aSP] using aligned
  obtain ⟨hasPair, lowRead, highRead, lowWrite, highWrite, lowOrder, highOrder⟩ :=
    pairAccess (value a 9) (value a 10)
  have pair : historyPairMemory a =
      (s.mem.write64 (s.sp + 128) (value a 9)).write64 (s.sp + 136) (value a 10) := by
    rw [historyPairMemory, aMem, aSP]
  obtain ⟨b, select, bPC, bRunning, bSP, bMem, bCurrent, bEarliest, selectSaved⟩ :=
    span_select base a (aMem.symm ▸ image) aRunning aPC aAligned
      (by rw [aMem, aSP]; exact cursorWritable) (by rw [aMem, aSP]; exact countWritable) (pair.symm ▸ hasPair)
      (by rw [pair, aSP]; exact lowRead) (by rw [pair, aSP]; exact highRead)
  have bAligned : b.spAligned = true := by simpa [State.spAligned, bSP] using aAligned
  have ordered : (value b 9).toNat ≤ (value b 11).toNat := by
    rw [bEarliest, bCurrent, current, pair, aSP]
    unfold spanSelection
    split
    · exact Nat.le_refl _
    · split
      · exact lowOrder
      · split
        · exact highOrder
        · exact Nat.le_refl _
  have spanPair : spanPairMemory b =
      (((s.mem.write64 (s.sp + 128) (value a 9)).write64 (s.sp + 136) (value a 10)).write64
        (s.sp + 144) (value b 9)).write64 (s.sp + 152) (value s 11) := by
    rw [spanPairMemory, bMem, pair, bSP, aSP, bCurrent, current]
  obtain ⟨hasSpan, spanRead, spanWrite⟩ := spanAccess (value a 9) (value a 10) (value b 9)
  have bImage : HasImage base b.mem := by rw [bMem, pair]; exact hasPair
  have lowWritable : b.mem.canWrite (b.sp + 144) 8 = true := by rw [bMem, pair, bSP, aSP]; exact lowWrite
  have highWritable : b.mem.canWrite (b.sp + 152) 8 = true := by rw [bMem, pair, bSP, aSP]; exact highWrite
  have spanImage : HasImage base (spanPairMemory b) := by rw [spanPair]; exact hasSpan
  have spanReadable : (spanPairMemory b).canRead (b.sp + 160) 8 = true := by rw [spanPair, bSP, aSP]; exact spanRead
  have spanWritable : (spanPairMemory b).canWrite (b.sp + 160) 8 = true := by rw [spanPair, bSP, aSP]; exact spanWrite
  obtain ⟨t, update, tPC, tRunning, tSP, tMem, size, commitSaved⟩ :=
    span_commit base b bImage bRunning bPC bAligned lowWritable highWritable
      spanImage spanReadable spanWritable ordered
  have earliest : value b 9 =
      spanSelection
        (((s.mem.write64 (s.sp + 128) (value a 9)).write64 (s.sp + 136) (value a 10)).read64 (s.sp + 144))
        (((s.mem.write64 (s.sp + 128) (value a 9)).write64 (s.sp + 136) (value a 10)).read64 (s.sp + 152))
        (value s 11) (value a 12) := by
    rw [bEarliest, pair, aSP, current]
  have run := fetchedAppend base s a t _ _ scan (fetchedAppend base a b t _ _ select update)
  refine ⟨t, spanCommitValue b, ?_, tPC, tRunning, tSP.trans (bSP.trans aSP), ?_, ?_, (scanSaved.trans selectSaved).trans commitSaved⟩
  · rw [pair, bSP, aSP, cursor, remaining, cross, ← List.append_assoc] at run
    exact run
  · rw [tMem, spanPair, bSP, aSP, earliest, cursor, remaining, cross]
  · rw [size, spanPair, bSP, aSP, bCurrent, current, earliest, cursor, remaining, cross]

/-- At a qualifying newly lost packet, the linked body restores the
history cursor and count and clears the crossed-ACK accumulator. -/
theorem load_history_cursor (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 101) (aligned : s.spAligned = true)
    (cursorReadable : s.mem.canRead (s.sp + 128) 8 = true)
    (countReadable : s.mem.canRead (s.sp + 136) 8 = true) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 101) 4, .read (s.sp + 128) 16, .fetch (addr base 102) 4] t ∧
      t.pc = addr base 103 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 9 = s.mem.read64 (s.sp + 128) ∧ value t 10 = s.mem.read64 (s.sp + 136) ∧
      value t 11 = value s 11 ∧ value t 12 = 0 ∧ HistorySaved s t := by
  let load := Instr.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 128)
  let clear := Instr.moveWide .W64 .MOVZ (.gpr 12) 0 0
  let a := atPC base 102
    (set (set s 9 (s.mem.read64 (s.sp + 128))) 10 (s.mem.read64 (s.sp + 136)))
  let t := atPC base 103 (set a 12 0)
  have first : (program base).evalInst load s = a := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 128) 8 && s.mem.canRead (s.sp + 128 + 8) 8)
      then _ else _) = _
    have sum : s.sp + 128 + 8 = s.sp + 136 := by bv_omega
    rw [sum, cursorReadable, countReadable]
    simp [a, atPC, addr, value, set, State.setPC, State.advancePC, State.readReg64, State.writeReg64,
      Memory.readSized, State.writeReg, pc, instructionAddress, BitVec.add_assoc]
  have second : (program base).evalInst clear a = t := by
    simp [clear, Program.evalInst, execInstWithSvc, a, t, atPC, addr,
      set, State.setPC, State.advancePC, State.writeReg64, State.writeReg,
      instructionAddress, BitVec.add_assoc]
  have tail := stepAt base a t t ⟨102, by decide⟩ clear image running rfl
    (by decide +kernel) second (.done t)
  have run := stepAt base s a t ⟨101, by decide⟩ load image running pc (by decide +kernel) first tail
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [observe, load, clear, pc, a, atPC, set, State.setPC, State.readReg64, State.writeReg64] using run
  all_goals simp [t, a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

  · intro r outside
    have neq (n : BitVec 5) (lo : 9 ≤ n.toNat) (hi : n.toNat ≤ 14) : r ≠ n := by
      intro same
      rw [same] at outside
      omega
    simp [t, a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, neq 9#5 (by decide) (by decide), neq 10#5 (by decide) (by decide),
      neq 12#5 (by decide) (by decide)]

/-- Persistent congestion considers only newly lost endpoints strictly
after the first RTT sample. The all-ones sentinel follows the skip branch. -/
theorem first_rtt_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 98)
    (readable : s.mem.canRead (value s 19 + 2288) 8 = true) :
    let first := s.mem.read64 (value s 19 + 2288)
    ∃ t, Fetched (program base) s
      [.fetch (addr base 98) 4, .read (value s 19 + 2288) 8,
        .fetch (addr base 99) 4, .fetch (addr base 100) 4] t ∧
      t.pc = addr base (if (value s 11#5).toNat ≤ first.toNat then 127 else 101) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ∀ r : BitVec 5, r ≠ 9 → value t r = value s r := by
  let first := s.mem.read64 (value s 19 + 2288)
  let flags := (AddWithCarry64 (value s 11#5) (~~~first) true).2
  let load := Instr.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2288)
  let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 9) .LSL 0
  let branch := Instr.bCond .LS 108
  let a := atPC base 99 (set s 9 first)
  let b := atPC base 100 (a.setPState flags)
  let t := atPC base (if (value s 11#5).toNat ≤ first.toNat then 127 else 101) b
  have e0 : (program base).evalInst load s = a := by
    rw [show (program base).evalInst load s = _ from loadAt base s 9 19 2288 readable]
    simp [a, first, atPC, addr, State.advancePC, State.setPC, set, State.writeReg64, pc,
      instructionAddress, BitVec.add_assoc]
  have e1 : (program base).evalInst compare a = b := by
    simp [compare, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
      State.writeReg, a, b, set, value, flags, atPC, addr, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, State.advancePC,
      instructionAddress, BitVec.add_assoc]
  have condition : ConditionHolds .LS flags = decide ((value s 11#5).toNat ≤ first.toNat) := by
    unfold ConditionHolds
    rw [show flags.c = decide (first.toNat ≤ (value s 11#5).toNat) from comparisonCarry _ _,
      show flags.z = decide ((value s 11#5).toNat = first.toNat) from comparisonZero _ _]
    have target : ((value s 11#5).toNat ≤ first.toNat) =
        (¬first.toNat ≤ (value s 11#5).toNat ∨ (value s 11#5).toNat = first.toNat) := by
      apply propext
      omega
    by_cases c : first.toNat ≤ (value s 11#5).toNat <;>
      by_cases z : (value s 11#5).toNat = first.toNat <;> simp [c, z, target]
  have e2 : (program base).evalInst branch b = t := by
    by_cases h : (value s 11#5).toNat ≤ first.toNat
    · have yes : ConditionHolds .LS flags = true := condition.trans (decide_eq_true h)
      simp [branch, Program.evalInst, execInstWithSvc, b, t, h, yes, atPC, addr,
        State.setPC, State.setPState, instructionAddress, BitVec.add_assoc]
    · have no : ConditionHolds .LS flags = false := condition.trans (decide_eq_false h)
      simp [branch, Program.evalInst, execInstWithSvc, b, t, h, no, atPC, addr,
        State.setPC, State.setPState, State.advancePC, instructionAddress, BitVec.add_assoc]
  have run2 := stepAt base b t t ⟨100, by decide⟩ branch image running rfl
    (by decide +kernel) e2 (.done t)
  have run1 := stepAt base a b t ⟨99, by decide⟩ compare image running rfl
    (by decide +kernel) e1 run2
  have run := stepAt base s a t ⟨98, by decide⟩ load image running pc (by decide +kernel) e0 run1
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_⟩
  · simpa [observe, load, compare, branch, pc, a, b, atPC, addr, set, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, value] using run
  · intro r other
    have otherReg : r ≠ 9#5 := other
    simp [t, a, b, atPC, set, value, State.setPC, State.setPState,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read, otherReg]

theorem maskGate (base : Word) (s : State) (i : Fin words.length)
    (r : BitVec 5) (mask offset : Word) (target : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base i.val)
    (testDecodes : decode words[i.val] = some (.logicalImm .W64 .ANDS .xzr (.gpr r) mask))
    (branchIndex : i.val + 1 < words.length)
    (branchDecodes : decode words[i.val + 1] = some (.bCond .EQ offset))
    (destination : addr base (i.val + 1) + offset = addr base target) :
    let clear := value s r &&& mask = 0#64
    ∃ t, Fetched (program base) s [.fetch (addr base i.val) 4, .fetch (addr base (i.val + 1)) 4] t ∧
      t.pc = addr base (if clear then target else i.val + 2) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧ t.regs = s.regs := by
  let inst := Instr.logicalImm .W64 .ANDS .xzr (.gpr r) mask
  let branch := Instr.bCond .EQ offset
  let a := (program base).evalInst inst s
  let t := atPC base (if value s r &&& mask = 0#64 then target else i.val + 2) a
  have aPC : a.pc = addr base (i.val + 1) := by
    simp [a, inst, Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.setPState, State.setPC, State.advancePC, pc, addr, instructionAddress,
      Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have zero : a.pstate.z = (value s r &&& mask == 0#64) := by
    simp [a, inst, Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.writeReg,
      State.readReg64, State.setPState, State.setPC, State.advancePC, value]
  have effect : (program base).evalInst branch a = t := by
    change (if ConditionHolds .EQ a.pstate then a.setPC (a.pc + offset) else a.advancePC) = t
    change (if a.pstate.z then _ else _) = _
    rw [zero, aPC, destination]
    by_cases h : value s r &&& mask = 0#64
    · rw [show (value s r &&& mask == 0#64) = true from beq_iff_eq.mpr h]
      simp [t, atPC, h]
    · rw [show (value s r &&& mask == 0#64) = false from beq_eq_false_iff_ne.mpr h]
      simp [t, atPC, h, State.advancePC, aPC, State.setPC, addr, instructionAddress,
        Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have tail := stepAt base a t t ⟨i.val + 1, branchIndex⟩ branch image running aPC
    branchDecodes effect (.done t)
  have path := stepAt base s a t i inst image running pc testDecodes rfl tail
  refine ⟨t, ?_, rfl, rfl, rfl, running, rfl⟩
  simpa only [observe, inst, branch, pc, aPC] using path

/-- The linked ARM64 lost path computes the highest lost in-flight send time
and branches to the first-RTT gate only for ack-eliciting rows. -/
theorem lost_flags_guard (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 91) :
    let flags := value s 9#5 >>> (24 : Nat)
    let flight := flags &&& 4 ≠ 0#64
    let elicited := flags &&& 2 ≠ 0#64
    ∃ t, Fetched (program base) s
      ([.fetch (addr base 91) 4, .fetch (addr base 92) 4, .fetch (addr base 93) 4] ++
        (if flight then [.fetch (addr base 94) 4, .fetch (addr base 95) 4] else []) ++
        [.fetch (addr base 96) 4, .fetch (addr base 97) 4]) t ∧
      t.pc = addr base (if elicited then 98 else 127) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (value t 26#5).toNat =
        (if flight then max (value s 11#5).toNat (value s 26#5).toNat else (value s 26#5).toNat) ∧
      ∀ r : BitVec 5, r ≠ 12#5 → r ≠ 26#5 → value t r = value s r := by
  let flags := value s 9#5 >>> (24 : Nat)
  let shift := Instr.bitfield .W64 .UBFM (.gpr 12) (.gpr 9) 24 63
  let a := atPC base 92 (set s 12 flags)
  have shifted : (program base).evalInst shift s = a := by
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [shift, Program.evalInst, execInstWithSvc, evalBitfield, eq, State.readReg, State.writeReg,
      a, atPC, addr, set, flags, value, State.setPC, State.writeReg64, State.advancePC, pc,
      instructionAddress, BitVec.add_assoc]
  have aFlags : value a 12#5 = flags := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have aReg (r : BitVec 5) (h : r ≠ 12#5) : value a r = value s r := by
    simp [a, atPC, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read, h]
  obtain ⟨b, test, bPC, bMem, bSP, bRunning, bRegs⟩ :=
    maskGate base a ⟨92, by decide⟩ 12#5 4 12 96 image running rfl
      (by decide +kernel) (by decide) (by decide +kernel) (by simp [addr, instructionAddress, BitVec.add_assoc])
  have bReg (r : BitVec 5) : value b r = value a r := by
    simp [value, State.readReg64, bRegs]
  rw [aFlags] at bPC
  change b.pc = addr base (if flags &&& 4 = 0#64 then 96 else 94) at bPC
  have bImage : HasImage base b.mem := by rw [bMem]; exact image
  have seek (u : State) (uPC : u.pc = addr base 96) (uMem : u.mem = s.mem) (uSP : u.sp = s.sp)
      (uRunning : u.status = .Running) (uFlags : value u 12#5 = flags) :
      ∃ t, Fetched (program base) u [.fetch (addr base 96) 4, .fetch (addr base 97) 4] t ∧
        t.pc = addr base (if flags &&& 2 ≠ 0#64 then 98 else 127) ∧
        t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
        ∀ r : BitVec 5, value t r = value u r := by
    have uImage : HasImage base u.mem := by rw [uMem]; exact image
    obtain ⟨t, run, target, memory, stack, live, regs⟩ :=
      maskGate base u ⟨96, by decide⟩ 12#5 2 120 127 uImage uRunning uPC
        (by decide +kernel) (by decide) (by decide +kernel) (by simp [addr, instructionAddress, BitVec.add_assoc])
    rw [uFlags] at target
    refine ⟨t, run, ?_, memory.trans uMem, stack.trans uSP, live, ?_⟩
    · rw [target]
      by_cases h : flags &&& 2 = 0#64 <;> simp [h]
    · intro r
      simp [value, State.readReg64, regs]
  have enter {t : State} {tail : List MachineEvent} (run : Fetched (program base) b tail t) :
      Fetched (program base) s
        ([.fetch (addr base 91) 4, .fetch (addr base 92) 4, .fetch (addr base 93) 4] ++ tail) t := by
    have following := fetchedAppend base a b t _ _ test run
    have first := stepAt base s a t ⟨91, by decide⟩ shift image running pc
      (by decide +kernel) shifted following
    simpa only [observe, shift, pc, List.cons_append, List.nil_append] using first
  by_cases included : flags &&& 4 = 0#64
  · rw [if_pos included] at bPC
    obtain ⟨t, run, exit, memory, stack, live, regs⟩ :=
      seek b bPC bMem bSP bRunning ((bReg 12).trans aFlags)
    refine ⟨t, ?_, exit, memory, stack, live, ?_, ?_⟩
    · have skipped : ¬(value s 9#5 >>> (24 : Nat) &&& 4 ≠ 0#64) := not_not_intro included
      simpa only [if_neg skipped, List.append_nil] using enter run
    · rw [regs, bReg, aReg 26#5 (by decide)]
      simp only [show ¬(value s 9#5 >>> (24 : Nat) &&& 4 ≠ 0#64) from not_not_intro included, if_false]
    · intro r h12 _
      exact (regs r).trans ((bReg r).trans (aReg r h12))
  · rw [if_neg included] at bPC
    let current := value s 11#5
    let previous := value s 26#5
    let nzcv := (AddWithCarry64 current (~~~previous) true).2
    let latest := if previous.toNat < current.toNat then current else previous
    let compare := Instr.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0
    let select := Instr.condSelect .W64 .CSEL (.gpr 26) (.gpr 11) (.gpr 26) .HI
    let c := atPC base 95 (b.setPState nzcv)
    let d := atPC base 96 (set c 26 latest)
    have oldReg (r : BitVec 5) (h : r ≠ 12#5) : value b r = value s r :=
      (bReg r).trans (aReg r h)
    have cmp : (program base).evalInst compare b = c := by
      have sent : value b 11#5 = current := oldReg 11 (by decide)
      have old : value b 26#5 = previous := oldReg 26 (by decide)
      have effect : (program base).evalInst compare b =
          (b.setPState (AddWithCarry64 (value b 11#5) (~~~(value b 26#5)) true).2).advancePC := by
        simp [compare, Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64,
          State.readReg, State.writeReg, State.writeReg64, value]
      rw [effect, sent, old]
      simp [c, atPC, addr, State.setPState, State.advancePC, State.setPC, bPC, nzcv,
        instructionAddress, BitVec.add_assoc]
    have cond : ConditionHolds .HI nzcv = decide (previous.toNat < current.toNat) := by
      change (nzcv.c && !nzcv.z) = _
      rw [show nzcv.c = decide (previous.toNat ≤ current.toNat) from comparisonCarry _ _,
        show nzcv.z = decide (current.toNat = previous.toNat) from comparisonZero _ _]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    have choose : (program base).evalInst select c = d := by
      have sent : value c 11#5 = current := oldReg 11 (by decide)
      have old : value c 26#5 = previous := oldReg 26 (by decide)
      change (set c 26 (if ConditionHolds .HI nzcv then value c 11#5 else value c 26#5)).advancePC = d
      rw [sent, old, cond]
      simp only [decide_eq_true_eq]
      simp [d, c, latest, atPC, addr, set, State.setPC, State.setPState, State.writeReg64,
        State.advancePC, instructionAddress, BitVec.add_assoc]
    have dFlags : value d 12#5 = flags := by
      change value _ 12#5 = flags
      simpa [d, c, set, atPC, value, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read] using (bReg 12).trans aFlags
    obtain ⟨t, run, exit, memory, stack, live, regs⟩ := seek d rfl bMem bSP bRunning dFlags
    have second := stepAt base c d t ⟨95, by decide⟩ select bImage bRunning rfl
      (by decide +kernel) choose run
    have tail := stepAt base b c t ⟨94, by decide⟩ compare bImage bRunning bPC
      (by decide +kernel) cmp second
    refine ⟨t, ?_, exit, memory, stack, live, ?_, ?_⟩
    · have suffix : Fetched (program base) b
        [.fetch (addr base 94) 4, .fetch (addr base 95) 4,
          .fetch (addr base 96) 4, .fetch (addr base 97) 4] t := by
        simpa only [observe, compare, select, bPC, show c.pc = addr base 95 from rfl] using tail
      have taken : value s 9#5 >>> (24 : Nat) &&& 4 ≠ 0#64 := included
      simpa only [if_pos taken] using enter suffix
    · rw [regs]
      have new : value d 26#5 = latest := by
        simp [d, set, atPC, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
      rw [new, if_pos included]
      unfold latest
      split <;> dsimp only [current, previous] at * <;> omega
    · intro r h12 h26
      rw [regs]
      simpa [d, c, set, atPC, value, State.setPC, State.setPState, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read, h26] using oldReg r h12

end Quic.DetectLoss.ARM64
