import Proofs.QuicConnFindODCIDARM64Fetch

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false

def TraceAppend (a b : Trace) : Trace :=
  ⟨a.fetches ++ b.fetches,a.data ++ b.data⟩

inductive Prefix (prog : Program) (target : Word) : State → Trace → State → Prop where
  | done (s : State) : Prefix prog target s ⟨[],[]⟩ s
  | next {s t : State} {i : Instr} {events : Trace}
      (running : s.status = .Running) (notReturn : s.pc ≠ target)
      (loaded : prog.fetchMem s.mem s.pc = some i)
      (remaining : Prefix prog target (prog.evalInst i s) events t) :
      Prefix prog target s ⟨⟨.fetch,s.pc,4⟩ :: events.fetches,observe s i ++ events.data⟩ t

theorem Prefix.append {prog target s t u a b}
    (paths : Prefix prog target s a t)
    (tail : Prefix prog target t b u) : Prefix prog target s (TraceAppend a b) u := by
  induction paths with
  | done => exact tail
  | next running notReturn loaded _ ih =>
    simp only [TraceAppend, List.cons_append, List.append_assoc]
    exact .next running notReturn loaded (ih tail)

theorem Prefix.finish {prog target s t tr} (run : Prefix prog target s tr t)
    (last : t.pc = target) : Fetched prog target s tr t := by
  induction run with
  | done => exact .done _ last
  | next running notReturn loaded _ ih =>
    exact .next running notReturn loaded (ih last)

def instructionTrace (s : State) (i : Instr) : Trace := ⟨[⟨.fetch,s.pc,4⟩],observe s i⟩

theorem one {base target : Word} {s t : State} (site : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = ip base site.val) (notReturn : ip base site.val ≠ target)
    (eval : (program base).evalInst (atSite site) s = t) :
    Prefix (program base) target s (instructionTrace s (atSite site)) t := by
  rw [← eval]
  have opcode : (program base).fetchMem s.mem s.pc = some (atSite site) := by
    rw [pc]
    exact loadedAt loaded site
  have separate : s.pc ≠ target := by rw [pc]; exact notReturn
  have once := Prefix.next running separate opcode (Prefix.done ((program base).evalInst (atSite site) s))
  simpa [instructionTrace] using once

theorem load64 (prog : Program) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (g b) + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false (g d) (.Offset (g b) off)) s =
      (s.writeReg64 (g d) (s.mem.read64 (s.readReg64 (g b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem load32 (prog : Program) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (g b) + off) 4 = true) :
    prog.evalInst (.ldr .W32 .W32 false (g d) (.Offset (g b) off)) s =
      (s.writeReg64 (g d) ((s.mem.read32 (s.readReg64 (g b) + off)).setWidth 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

theorem store64 (prog : Program) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (g b) + off) 8 = true) :
    prog.evalInst (.str .X64 (g d) (.Offset (g b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (g b) + off) (s.readReg64 (g d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

def cmpFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem cmpImm (prog : Program) (s : State) (b : BitVec 5) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUBS .xzr (g b) imm false) s =
      (s.setPState (cmpFlags (s.readReg64 (g b)) (imm.zeroExtend 64))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
    State.writeReg, State.writeReg64, cmpFlags]

theorem cmpRegs (prog : Program) (s : State) (a b : BitVec 5) :
    prog.evalInst (.addSubShift .W64 .SUBS .xzr (g a) (g b) .LSL 0) s =
      (s.setPState (cmpFlags (s.readReg64 (g a)) (s.readReg64 (g b)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, cmpFlags]

theorem cmpCarry (a b : Word) : (cmpFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem addValue (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  change ((0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64).toNat = _
  simp only [BitVec.zero_add, BitVec.toNat_setWidth, BitVec.toNat_add]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

theorem subValue (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm, BitVec.toNat_not,
    BitVec.toNat_sub]
  omega

theorem cmpZero (a b : Word) : (cmpFlags a b).z = decide (a = b) := by
  change (((AddWithCarry64 a (~~~b) true).1) == 0) = _
  rw [subValue]
  have zero : a - b = 0#64 ↔ a = b := by bv_omega
  exact Bool.eq_iff_iff.mpr (by simpa using zero)

private theorem appendNat {m n : Nat} (a : BitVec m) (b : BitVec n) :
    (BitVec.append a b).toNat = a.toNat * 2^n + b.toNat := by
  change (a ++ b).toNat = _
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

theorem wordRead (m : Memory) (a : Word) : reader.word m a = m.read64 a := by
  apply BitVec.eq_of_toNat_eq
  rw [sizeWord]
  unfold Read.number
  rw [ofLEList]
  simp only [Read.bytes, reader, Memory.read64, appendNat, BitVec.add_zero,
    Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_succ, Fin.val_zero, UInt8.toNat_ofBitVec, Nat.reduceAdd]
  change _ = (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append (BitVec.append (m.read8 (a + 7#64)) (m.read8 (a + 6#64))) (m.read8 (a + 5#64))) (m.read8 (a + 4#64))) (m.read8 (a + 3#64))) (m.read8 (a + 2#64))) (m.read8 (a + 1#64))) (m.read8 a)).toNat
  rw [appendNat (m := 56) (n := 8), appendNat (m := 48) (n := 8), appendNat (m := 40) (n := 8), appendNat (m := 32) (n := 8), appendNat (m := 24) (n := 8), appendNat (m := 16) (n := 8), appendNat (m := 8) (n := 8)]
  omega

theorem dwordRead (m : Memory) (a : Word) :
    BitVec.ofNat 32 (reader.number m a 4) = m.read32 a := by
  apply BitVec.eq_of_toNat_eq
  have h : reader.number m a 4 < 2 ^ 32 := ofLEBound (reader.bytes m a 4)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  unfold Read.number
  rw [ofLEList]
  simp only [Read.bytes, reader, Memory.read32, appendNat, BitVec.add_zero,
    Vector.toList_ofFn, List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil,
    Fin.val_succ, Fin.val_zero, UInt8.toNat_ofBitVec, Nat.reduceAdd]
  change _ = (BitVec.append (BitVec.append (BitVec.append (m.read8 (a + 3#64)) (m.read8 (a + 2#64))) (m.read8 (a + 1#64))) (m.read8 a)).toNat
  rw [appendNat (m := 24) (n := 8), appendNat (m := 16) (n := 8), appendNat (m := 8) (n := 8)]
  omega

theorem addReg (prog : Program) (s : State) (d a b : BitVec 5) :
    prog.evalInst (.addSubShift .W64 .ADD (g d) (g a) (g b) .LSL 0) s =
      (s.writeReg64 (g d) (s.readReg64 (g a) + s.readReg64 (g b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, addValue]

theorem subReg (prog : Program) (s : State) (d a b : BitVec 5) :
    prog.evalInst (.addSubShift .W64 .SUB (g d) (g a) (g b) .LSL 0) s =
      (s.writeReg64 (g d) (s.readReg64 (g a) - s.readReg64 (g b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, subValue]

theorem addImm (prog : Program) (s : State) (d a : BitVec 5) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .ADD (g d) (g a) imm false) s =
      (s.writeReg64 (g d) (s.readReg64 (g a) + imm.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, addValue]

theorem subImm (prog : Program) (s : State) (d a : BitVec 5) (imm : BitVec 12) :
    prog.evalInst (.addSubImm .W64 .SUB (g d) (g a) imm false) s =
      (s.writeReg64 (g d) (s.readReg64 (g a) - imm.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
    State.readReg, State.writeReg, subValue]

end Quic.ConnFindODCID.ARM64
