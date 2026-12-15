import Requirements.QuicV2ARM64Prologue
import Proofs.QuicVgetARM64

namespace Quic.V2.ARM64
open Arm64

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem permByte (m : Memory) (a p : Word) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases h : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, h]
    | some c =>
      cases c with
      | mk permission byte =>
        cases permission <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.perm, Memory.write8, h]

private theorem permWord (m : Memory) (a p : Word) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permByte]

private theorem writeWord (m : Memory) (a p : Word) (v : Word) (n : Nat) :
    (m.write64 p v).canWrite a n = m.canWrite a n := by
  unfold Memory.canWrite
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, permWord, ih]

private def Covered (base : Word) (m n : Memory) :=
  ∀ k < 4 * words.length, m.cells (base + BitVec.ofNat 64 k) = n.cells (base + BitVec.ofNat 64 k)

private theorem saveWord {base : Word} {s : State} (e : PrologueEntry base s)
    {m : Memory} (same : Covered base m s.mem) (offset : Nat) (bounded : offset + 8 ≤ 96) (v : Word) :
    Covered base (m.write64 (frameBase s + BitVec.ofNat 64 offset) v) s.mem := by
  intro k hk
  rw [← same k hk]
  apply Quic.Vget.ARM64.stableCell
  intro j hj
  simpa [Quic.Vget.relativeAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    using e.separate k hk (offset + j) (by omega)

private theorem fetchedAt {base : Word} {s q t u : State} {event : Quic.Vget.TraceEvent}
    {events : List Quic.Vget.TraceEvent} (e : PrologueEntry base s) (i : Fin words.length)
    {instruction : Instr} (dec : decode words[i.val] = some instruction)
    (code : Covered base q.mem s.mem) (running : q.status = .Running)
    (pc : q.pc = base + BitVec.ofNat 64 (4 * i.val))
    (seen : observeReturn q instruction = event)
    (step : (program base).evalInst instruction q = t)
    (tail : FetchedReturn (program base) t events u) :
    FetchedReturn (program base) q (event :: events) u := by
  rw [← seen]
  apply FetchedReturn.next running ?_ step tail
  obtain ⟨aligned, executable, word⟩ := e.image i
  let p := base + BitVec.ofNat 64 (4 * i.val)
  have cells (k : Nat) (hk : k < 4) :
      q.mem.cells (p + BitVec.ofNat 64 k) = s.mem.cells (p + BitVec.ofNat 64 k) := by
    have hi := i.isLt
    simpa [p, BitVec.add_assoc, ← BitVec.ofNat_add] using code (4 * i.val + k) (by omega)
  obtain ⟨perm, _⟩ := Quic.Vget.ARM64.stableAll p 4 cells
  have exec : q.mem.canExec p 4 = true := by simpa only [Memory.canExec, perm] using executable
  have read : q.mem.read32 p = words[i.val] := by
    simpa only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)] using word
  rw [pc]
  simp only [program, Program.fetchMem, aligned, exec, read, dec, Bool.not_true, p]
  rfl

private theorem offsetPair (base : Word) (s : State) (a b : BitVec 5) (offset : Word)
    (aligned : s.spAligned = true) (first : s.mem.canWrite (s.sp + offset) 8 = true)
    (second : s.mem.canWrite (s.sp + offset + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp offset)) s =
      (s.setMem ((s.mem.write64 (s.sp + offset) (s.readReg64 (.gpr a))).write64
        (s.sp + offset + 8) (s.readReg64 (.gpr b)))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + offset) 8 && s.mem.canWrite (s.sp + offset + 8) 8) then _ else _) = _
  rw [first, second]
  rfl

private theorem firstPair (base : Word) (s : State)
    (aligned : s.spAligned = true) (first : s.mem.canWrite (frameBase s) 8 = true)
    (second : s.mem.canWrite (frameBase s + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-144))) s =
      ((s.setMem ((s.mem.write64 (frameBase s) (s.readReg64 (.gpr 29))).write64
        (frameBase s + 8#64) (s.readReg64 .lr))).writeReg64 .sp (frameBase s)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-144#64)) 8 &&
    s.mem.canWrite (s.sp + (-144#64) + 8#64) 8) then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, ← show frameBase s = s.sp - 144#64 by rfl]
  have hi : s.mem.canWrite (frameBase s + 8#64) 8 = true := second
  rw [first, hi]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, Memory.writeSized,
    State.readReg64, BitVec.sub_eq_add_neg, frameBase]

private theorem alignedSub (sp : Word) (h : (sp &&& 15#64) == 0#64) :
    ((sp - 144#64) &&& 15#64) == 0#64 := by
  simp only [beq_iff_eq] at h ⊢
  have mask (n : Nat) : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
  have low := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, mask] at low
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, mask, BitVec.toNat_sub]
  omega

private theorem framePointer (base : Word) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) s =
      (s.writeReg64 (.gpr 29) s.sp).advancePC := by
  simp [program, Program.evalInst, execInstWithSvc, State.readReg, State.readReg64, State.writeReg,
    evalAddSub, AddWithCarry64, BitVec.setWidth_add]

private def pairState (q : State) (a b : BitVec 5) (offset : Word) : State :=
  (q.setMem ((q.mem.write64 (q.sp + offset) (q.readReg64 (.gpr a))).write64
    (q.sp + offset + 8#64) (q.readReg64 (.gpr b)))).advancePC

@[simp] private theorem pairPC (q : State) (a b : BitVec 5) (offset : Word) :
    (pairState q a b offset).pc = q.pc + 4#64 := rfl

@[simp] private theorem pairRead (q : State) (a b r : BitVec 5) (offset : Word) :
    (pairState q a b offset).readReg64 (.gpr r) = q.readReg64 (.gpr r) := rfl

@[simp] private theorem pairSP (q : State) (a b : BitVec 5) (offset : Word) :
    (pairState q a b offset).sp = q.sp := rfl

@[simp] private theorem pairWrite (q : State) (a b : BitVec 5) (offset p : Word) :
    (pairState q a b offset).mem.canWrite p 8 = q.mem.canWrite p 8 := by
  change ((q.mem.write64 _ _).write64 _ _).canWrite p 8 = _
  rw [writeWord, writeWord]

private theorem pairMem (q : State) (a b : BitVec 5) (offset : Word) :
    (pairState q a b offset).mem = (q.mem.write64 (q.sp + offset) (q.readReg64 (.gpr a))).write64
      (q.sp + offset + 8#64) (q.readReg64 (.gpr b)) := rfl

private theorem coverPair {base : Word} {s q : State} {a b : BitVec 5} (e : PrologueEntry base s)
    (sp : q.sp = frameBase s) (same : Covered base q.mem s.mem)
    (off : Nat) (bounded : off + 16 ≤ 96) :
    Covered base (pairState q a b (BitVec.ofNat 64 off)).mem s.mem := by
  change Covered base ((q.mem.write64 (q.sp + BitVec.ofNat 64 off) (q.readReg64 (.gpr a))).write64
    (q.sp + BitVec.ofNat 64 off + 8#64) (q.readReg64 (.gpr b))) s.mem
  rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact saveWord e (saveWord e same off (by omega) (q.readReg64 (.gpr a))) (off + 8)
    (by omega) (q.readReg64 (.gpr b))

theorem prologue_fetched : PrologueExpected := by
  intro base s e
  let s1 := ((s.setMem ((s.mem.write64 (frameBase s) (s.readReg64 (.gpr 29))).write64
      (frameBase s + 8#64) (s.readReg64 .lr))).writeReg64 .sp (frameBase s)).advancePC
  let s2 := (s1.writeReg64 (.gpr 29) s1.sp).advancePC
  let s3 := pairState s2 19 20 16
  let s4 := pairState s3 21 22 32
  let s5 := pairState s4 23 24 48
  let s6 := pairState s5 25 26 64
  let s7 := pairState s6 27 28 80
  have aligned : ((frameBase s &&& 15#64) == 0#64) = true := alignedSub s.sp e.aligned
  have initial : Covered base s.mem s.mem := fun _ _ => rfl
  have code1 : Covered base s1.mem s.mem := by
    have first := saveWord e initial 0 (by decide) (s.readReg64 (.gpr 29))
    rw [BitVec.add_zero] at first
    exact saveWord e first 8 (by decide) (s.readReg64 .lr)
  have code3 : Covered base s3.mem s.mem := coverPair e rfl code1 16 (by decide)
  have code4 : Covered base s4.mem s.mem := coverPair e rfl code3 32 (by decide)
  have code5 : Covered base s5.mem s.mem := coverPair e rfl code4 48 (by decide)
  have code6 : Covered base s6.mem s.mem := coverPair e rfl code5 64 (by decide)
  have given (r : BitVec 5) (p : Word) (member : (r, p) ∈ savedRegisters) :
      s.mem.canWrite (frameBase s + p) 8 = true := e.write r p member
  have later (r : BitVec 5) (p : Word) (member : (r, p) ∈ savedRegisters) :
      s2.mem.canWrite (frameBase s + p) 8 = true := by
    change ((s.mem.write64 _ _).write64 _ _).canWrite (frameBase s + p) 8 = true
    rw [writeWord, writeWord]
    exact given r p member
  have prefixPC : s2.pc = base + 8#64 := by
    change s.pc + 4#64 + 4#64 = _
    rw [e.pc, BitVec.add_assoc]
    rfl
  have prefixSP : s2.sp = frameBase s := rfl
  have preserved (r : BitVec 5) (hr : r ≠ 29#5) :
      s2.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp [s2, s1, State.readReg64, State.advancePC, State.writeReg64, State.setMem,
      RegFile.read, RegFile.write, hr]
  refine ⟨s7, rfl, ?_, ?_, e.running, rfl, ?_, ?_, ?_⟩
  · unfold prologueTrace
    have entryPC : s.pc = base + BitVec.ofNat 64 0 := by simpa using e.pc
    refine fetchedAt e ⟨0, by decide⟩ (by decide +kernel) initial e.running entryPC ?_
      (firstPair base s e.aligned (by simpa using given 29 0 (by decide)) (given 30 8 (by decide))) ?_
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64, e.pc,
        frameBase, BitVec.sub_eq_add_neg]
    refine fetchedAt (q := s1) (t := s2) e ⟨1, by decide⟩ (by decide +kernel) code1 e.running ?_ ?_
      (framePointer base s1) ?_
    · change s.pc + 4#64 = _
      rw [e.pc]
      rfl
    · simp [observeReturn, Quic.Vget.ARM64.observeStep, s1, State.writeReg64, State.setMem,
        State.advancePC, e.pc]
    refine fetchedAt (q := s2) (t := s3) e ⟨2, by decide⟩ (instruction := .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16))
      (by decide +kernel) code1 e.running ?_ ?_
      (offsetPair base s2 19 20 16 aligned ?_ ?_) ?_
    · simp [prefixPC, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64,
        prefixPC, prefixSP, BitVec.add_assoc]
    · simpa [BitVec.add_assoc] using later 19 16 (by decide)
    · simpa [BitVec.add_assoc] using later 20 24 (by decide)
    refine fetchedAt (q := s3) (t := s4) e ⟨3, by decide⟩ (instruction := .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32))
      (by decide +kernel) code3 e.running ?_ ?_
      (offsetPair base s3 21 22 32 aligned ?_ ?_) ?_
    · simp [prefixPC, s3, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64,
        s3, prefixPC, prefixSP, BitVec.add_assoc]
    · simpa [s3, BitVec.add_assoc] using later 21 32 (by decide)
    · simpa [s3, BitVec.add_assoc] using later 22 40 (by decide)
    refine fetchedAt (q := s4) (t := s5) e ⟨4, by decide⟩ (instruction := .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48))
      (by decide +kernel) code4 e.running ?_ ?_
      (offsetPair base s4 23 24 48 aligned ?_ ?_) ?_
    · simp [prefixPC, s3, s4, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64,
        s3, s4, prefixPC, prefixSP, BitVec.add_assoc]
    · simpa [s3, s4, BitVec.add_assoc] using later 23 48 (by decide)
    · simpa [s3, s4, BitVec.add_assoc] using later 24 56 (by decide)
    refine fetchedAt (q := s5) (t := s6) e ⟨5, by decide⟩ (instruction := .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64))
      (by decide +kernel) code5 e.running ?_ ?_
      (offsetPair base s5 25 26 64 aligned ?_ ?_) ?_
    · simp [prefixPC, s3, s4, s5, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64,
        s3, s4, s5, prefixPC, prefixSP, BitVec.add_assoc]
    · simpa [s3, s4, s5, BitVec.add_assoc] using later 25 64 (by decide)
    · simpa [s3, s4, s5, BitVec.add_assoc] using later 26 72 (by decide)
    refine fetchedAt (q := s6) (t := s7) e ⟨6, by decide⟩ (instruction := .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80))
      (by decide +kernel) code6 e.running ?_ ?_
      (offsetPair base s6 27 28 80 aligned ?_ ?_) (.done s7)
    · simp [prefixPC, s3, s4, s5, s6, BitVec.add_assoc]
    · simp [observeReturn, evalAddrMode, AddrMode.baseReg, State.readReg64,
        s3, s4, s5, s6, prefixPC, prefixSP, BitVec.add_assoc]
    · simpa [s3, s4, s5, s6, BitVec.add_assoc] using later 27 80 (by decide)
    · simpa [s3, s4, s5, s6, BitVec.add_assoc] using later 28 88 (by decide)
  · simp [s7, s6, s5, s4, s3, prefixPC, BitVec.add_assoc]
  · change s2.readReg64 (.gpr 29#5) = frameBase s
    have current : s1.sp = frameBase s := rfl
    simp [s2, State.advancePC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, current]
  · have h19 := preserved 19#5 (by decide)
    have h20 := preserved 20#5 (by decide)
    have h21 := preserved 21#5 (by decide)
    have h22 := preserved 22#5 (by decide)
    have h23 := preserved 23#5 (by decide)
    have h24 := preserved 24#5 (by decide)
    have h25 := preserved 25#5 (by decide)
    have h26 := preserved 26#5 (by decide)
    have h27 := preserved 27#5 (by decide)
    have h28 := preserved 28#5 (by decide)
    have prefixMem : s2.mem = (s.mem.write64 (frameBase s) (s.readReg64 (.gpr 29#5))).write64
        (frameBase s + 8#64) (s.readReg64 .lr) := rfl
    simp [s7, s6, s5, s4, s3, pairMem, frameMemory, saveOrder, prefixMem, prefixSP, BitVec.add_assoc,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28]
  · intro r hr
    simpa only [s7, s6, s5, s4, s3, pairRead] using preserved r hr

#print axioms prologue_fetched

end Quic.V2.ARM64
