import Proofs.QuicCrxCompactARM64ShiftLoop

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def slidTail (slot : Nat → Word) (ranges : Nat → Word × Word)
    (m : Memory) (i : Nat) : Nat → Memory
  | 0 => m
  | n+1 =>
    let r := ranges (i+1)
    slidTail slot ranges (storeRange m (slot i) r.1 r.2) (i+1) n

def slideTailTrace (base : Word) (slot : Nat → Word) (i : Nat) : Nat → List Observation
  | 0 => [plain base 61]
  | n+1 => slideTrace base (slot i) ++ slideTailTrace base slot (i+1) n

structure SlideLoan (base : Word) (slot : Nat → Word) (ranges : Nat → Word × Word)
    (i n : Nat) (s : State) : Prop where
  pc : s.cpu.pc = site base 61
  live : s.cpu.status = .Running
  image : Image base s.cpu.mem
  counter : (reg s.cpu 2#5).toNat = n
  cursor : reg s.cpu 6#5 = slot i
  bound : i+n < 4
  readRange : ∀ j, i < j → j ≤ i+n → s.cpu.mem.canRead (slot j) 8 = true ∧
    s.cpu.mem.canRead (offset (slot j) 8) 8 = true
  writeRange : ∀ j, i ≤ j → j < i+n → s.cpu.mem.canWrite (slot j) 8 = true ∧
    s.cpu.mem.canWrite (offset (slot j) 8) 8 = true
  values : ∀ j, i < j → j ≤ i+n → s.cpu.mem.read64 (slot j) = (ranges j).1 ∧
    s.cpu.mem.read64 (offset (slot j) 8) = (ranges j).2

structure SlideResult (base : Word) (finalMem : Memory) (s t : State) : Prop where
  pc : t.cpu.pc = site base 70
  memory : t.cpu.mem = finalMem
  saved : ∀ r : BitVec 5, 9 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r
  shell : {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu
  permissions : t.cpu.mem.perm = s.cpu.mem.perm
  image : Image base t.cpu.mem
  outside : t.outside = s.outside
  live : t.cpu.status = .Running

theorem slideLoop {base stop : Word} {slot : Nat → Word} {ranges : Nat → Word × Word}
    {i n : Nat} {s : State}
    (geometry : SlotGeometry base slot)
    (loan : SlideLoan base slot ranges i n s)
    (away : ∀ j : Fin words.length, site base j.val ≠ stop) :
    ∃ t, Chain (step base stop) s (slideTailTrace base slot i n) t ∧
      SlideResult base (slidTail slot ranges s.cpu.mem i n) s t := by
  induction n generalizing i s with
  | zero =>
    let t := {s with cpu := s.cpu.setPC (site base 70)}
    have zero : reg s.cpu 2#5 = 0#64 := BitVec.eq_of_toNat_eq loan.counter
    exact ⟨t, slideExit loan.pc loan.live loan.image away zero, rfl, rfl, fun _ _ => rfl,
      (by cases s; rfl), rfl, loan.image, rfl, loan.live⟩
  | succ n ih =>
    let c := slidOne base s
    let p := slot i
    let vals := ranges (i+1)
    have positive : reg s.cpu 2#5 ≠ 0#64 := by
      intro eq
      have h := loan.counter
      rw [eq] at h
      contradiction
    have addr : nextRangeAddress s = slot (i+1) := by
      change offset (reg s.cpu 6#5) 16 = _
      rw [loan.cursor]
      exact (geometry.stepSlot i).symm
    have bounds : i < 4 := by have h := loan.bound; omega
    have rd := loan.readRange (i+1) (by omega) (by omega)
    have wr := loan.writeRange i (by omega) (by omega)
    have data := loan.values (i+1) (by omega) (by omega)
    have apart : ∀ j k, j < 16 → k < 288 → offset p j ≠ offset base k :=
      fun j k hj hk => geometry.codeApart i j k bounds hj hk
    have hstep := slideOne (s := s) loan.pc loan.live loan.image away positive
      (by change s.cpu.mem.canRead (nextRangeAddress s) 8 = true; rw [addr]; exact rd.1)
      (by rw [← show offset (nextRangeAddress s) 8 = offset (reg s.cpu 6) 24 by
        exact offsetAdd (reg s.cpu 6) 16 8, addr]; exact rd.2)
      (by show s.cpu.mem.canWrite (reg s.cpu 6#5) 8 = true; rw [loan.cursor]; exact wr.1)
      (by show s.cpu.mem.canWrite (offset (reg s.cpu 6#5) 8) 8 = true; rw [loan.cursor]; exact wr.2)
      (by intro j k hj hk; change offset (reg s.cpu 6#5) j ≠ _; rw [loan.cursor]; exact apart j k hj hk)
    have mem : c.cpu.mem = storeRange s.cpu.mem p vals.1 vals.2 := by
      change storeRange s.cpu.mem (reg s.cpu 6#5) (s.cpu.mem.read64 (nextRangeAddress s))
        (s.cpu.mem.read64 (offset (reg s.cpu 6#5) 24)) = _
      rw [← show offset (nextRangeAddress s) 8 = offset (reg s.cpu 6#5) 24 by
        exact offsetAdd (reg s.cpu 6#5) 16 8, addr, loan.cursor, data.1, data.2]
    have perm : c.cpu.mem.perm = s.cpu.mem.perm := by rw [mem, rangePerm]
    have preserved (r : BitVec 5) (keep : 9 < r.toNat) : c.cpu.regs.read r = s.cpu.regs.read r := by
      have n2 : r ≠ 2#5 := by rintro rfl; contradiction
      have n6 : r ≠ 6#5 := by rintro rfl; contradiction
      have n7 : r ≠ 7#5 := by rintro rfl; contradiction
      have n9 : r ≠ 9#5 := by rintro rfl; contradiction
      simp [c, slidOne, State.setPC, State.setMem, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, n2, n6, n7, n9]
    have ccount : (reg c.cpu 2#5).toNat = n := by
      have eq : reg c.cpu 2#5 = reg s.cpu 2#5 - 1 := by
        simp [c, slidOne, State.setPC, State.setMem, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write]
      rw [eq, BitVec.toNat_sub, loan.counter]
      have bound := (reg s.cpu 2#5).isLt
      rw [loan.counter] at bound
      have modArg : 2^64 - 1 + (n+1) = n + 2^64 := by omega
      change (2^64 - 1 + (n+1)) % 2^64 = _
      rw [modArg, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have cAddr : reg c.cpu 6#5 = slot (i+1) := by
      simpa [c, slidOne, nextRangeAddress, State.setPC, State.setMem, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write] using addr
    have nextLoan : SlideLoan base slot ranges (i+1) n c := by
      refine ⟨rfl, loan.live, ?_, ccount, cAddr, (by have h := loan.bound; omega), ?_, ?_, ?_⟩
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
          exact geometry.separate j i x y (by have h := loan.bound; omega) bounds (by omega) hx hy
        obtain ⟨same0, same8⟩ := rangeWordsOutside s.cpu.mem p (slot j) vals.1 vals.2 distinct
        rw [same0, same8]
        exact loan.values j (by omega) (by omega)
    obtain ⟨t, tail, result⟩ := ih nextLoan
    refine ⟨t, ?_, result.pc, ?_, ?_, ?_, result.permissions.trans perm,
      result.image, result.outside, result.live⟩
    · have run : Chain (step base stop) s (slideTrace base (slot i)) c := by
        rw [← loan.cursor]
        exact hstep
      exact chainAppend run tail
    · simpa [slidTail, mem, vals, p] using result.memory
    · intro r h
      exact (result.saved r h).trans (preserved r h)
    · have eq := congrArg (fun cpu : CPU =>
        {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem}) result.shell
      exact eq.trans (by cases s; rfl)

end Quic.CrxCompact.ARM64
