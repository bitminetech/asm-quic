import Proofs.QuicRecvPNARM64Exit

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000

def moveRegister (dst src : BitVec 5) : Instr :=
  .logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0

def moved (s : State) (dst : BitVec 5) (value : Word) : State :=
  (s.writeReg64 (.gpr dst) value).advancePC

theorem moveRegisterExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (dst src : BitVec 5) (decoded : instAt site = some (moveRegister dst src)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] [] (moved s dst (w s src)) := by
  apply neutralStep site ready pc decoded
  · simp [moveRegister, moved, Program.evalInst, execInstWithSvc, evalLogical,
      State.readReg, State.readReg64, State.writeReg, w, shiftVal, shift64]
  · simp [moveRegister, observe, plain, pc]
  · rfl

def moveConstant (dst : BitVec 5) (imm : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (.gpr dst) imm 0

theorem moveConstantExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (dst : BitVec 5) (imm : BitVec 16) (decoded : instAt site = some (moveConstant dst imm)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] [] (moved s dst (imm.setWidth 64)) := by
  apply neutralStep site ready pc decoded
  · simp [moveConstant, moved, Program.evalInst, execInstWithSvc, State.writeReg]
  · simp [moveConstant, observe, plain, pc]
  · rfl

def addConstant (dst : BitVec 5) (src : Reg) (imm : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (.gpr dst) src imm false

theorem addConstantExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (dst : BitVec 5) (src : Reg) (imm : BitVec 12)
    (decoded : instAt site = some (addConstant dst src imm)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] []
      (moved s dst (s.readReg64 src + imm.setWidth 64)) := by
  apply neutralStep site ready pc decoded
  · simp [addConstant, moved, Program.evalInst, execInstWithSvc, State.writeReg,
      State.readReg, evalAddSub, addWord]
  · simp [addConstant, observe, plain, pc]
  · rfl

def readWordAt (dst src : BitVec 5) (off : Word) : Instr :=
  .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)

def wordRead (base : Address) (off : Nat) (p : Address) : Access :=
  let pc := addr base off
  ⟨pc, pc, 4, some (p, 8), none⟩

theorem readWordExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (dst src : BitVec 5) (off : Word) (decoded : instAt site = some (readWordAt dst src off))
    (allowed : s.mem.canRead (w s src + off) 8 = true) :
    Fragment l s [wordRead l.actualEntry (4 * site.val) (w s src + off)] []
      (moved s dst (s.mem.read64 (w s src + off))) := by
  have eval : (slice l .recv).evalInst (readWordAt dst src off) s =
      moved s dst (s.mem.read64 (w s src + off)) := by
    unfold w at allowed
    simp [readWordAt, moved, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, w]
  have executed := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc decoded) (recvScalar site decoded) (Fragment.done ((slice l .recv).evalInst (readWordAt dst src off) s))
  rw [eval] at executed
  simpa [callsAt, observe, readWordAt, evalAddrMode, wordRead, pc, w] using executed

def compareConstant (src : BitVec 5) (imm : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr (.gpr src) imm false

def comparedConstant (s : State) (src : BitVec 5) (imm : BitVec 12) : State :=
  (s.setPState (flags (w s src) (imm.setWidth 64))).advancePC

theorem compareConstantExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (src : BitVec 5) (imm : BitVec 12)
    (decoded : instAt site = some (compareConstant src imm)) :
    Fragment l s [plain l.actualEntry (4 * site.val)] [] (comparedConstant s src imm) := by
  apply neutralStep site ready pc decoded
  · simp [compareConstant, comparedConstant, Program.evalInst, execInstWithSvc, State.writeReg,
      State.writeReg64, State.readReg, evalAddSub, flags, w]
  · simp [compareConstant, observe, plain, pc]
  · rfl

theorem startBodyDecodes :
    instAt ⟨7, by decide⟩ = some (moveRegister 21 0) ∧
    instAt ⟨8, by decide⟩ = some (readWordAt 22 1 0) ∧
    instAt ⟨9, by decide⟩ = some (moveRegister 26 2) ∧
    instAt ⟨10, by decide⟩ = some (addConstant 23 (.gpr 21) 80) ∧
    instAt ⟨11, by decide⟩ = some (readWordAt 24 21 72) ∧
    instAt ⟨12, by decide⟩ = some (compareConstant 24 12) ∧
    instAt ⟨13, by decide⟩ = some (.bCond .HI 196) ∧
    instAt ⟨14, by decide⟩ = some (moveConstant 25 0) := by decide +kernel

theorem storeWordExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (src base : Reg) (off : Word) (decoded : instAt site = some (.str .X64 src (.Offset base off)))
    (aligned : checkRegSPAligned s base = true)
    (allowed : s.mem.canWrite (s.readReg64 base + off) 8 = true) :
    Fragment l s [⟨s.pc, s.pc, 4, none, some (s.readReg64 base + off, 8)⟩] []
      ((s.setMem (s.mem.write64 (s.readReg64 base + off) (s.readReg64 src))).advancePC) := by
  let inst : Instr := .str .X64 src (.Offset base off)
  have eval : (slice l .recv).evalInst inst s =
      (s.setMem (s.mem.write64 (s.readReg64 base + off) (s.readReg64 src))).advancePC := by
    change (if !checkRegSPAligned s base then _ else _) = _
    rw [aligned]
    change (if !s.mem.canWrite (s.readReg64 base + off) 8 then _ else _) = _
    rw [allowed]
    rfl
  have executed := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc decoded) (recvScalar site decoded) (Fragment.done ((slice l .recv).evalInst inst s))
  rw [eval] at executed
  simpa [inst, callsAt, observe, evalAddrMode] using executed

theorem movedSelf (s : State) (r : BitVec 5) (r31 : r ≠ 31#5) (value : Word) :
    w (moved s r value) r = value := by
  simp [moved, w, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, r31]

theorem movedOther (s : State) (r q : BitVec 5) (other : q ≠ r) (value : Word) :
    w (moved s r value) q = w s q := by
  by_cases dst : r = 31#5
  · subst r
    rfl
  · simp [moved, w, State.readReg64, State.writeReg64, State.advancePC,
      RegFile.read, RegFile.write, dst, other]

def bodyStartEvents (base space pn : Address) : List Access :=
  [plain base 28, wordRead base 32 pn, plain base 36, plain base 40,
   wordRead base 44 (space + 72), plain base 48, plain base 52]

def prepare1 (s : State) := moved s 21 (w s 0)
def prepare2 (s : State) := moved (prepare1 s) 22 (s.mem.read64 (w s 1))
def prepare3 (s : State) := moved (prepare2 s) 26 (w s 2)
def prepare4 (s : State) := moved (prepare3 s) 23 (w s 0 + 80)
def prepare5 (s : State) := moved (prepare4 s) 24 (s.mem.read64 (w s 0 + 72))
def prepare6 (s : State) := comparedConstant (prepare5 s) 24 12

def prepared (base : Address) (s : State) : State :=
  let q := prepare6 s
  if (s.mem.read64 (w s 0 + 72)).toNat > 12 then
    q.setPC (addr base 248)
  else
    moved q.advancePC 25 0

def bodyEvents (base : Address) (s : State) : List Access :=
  bodyStartEvents base (w s 0) (w s 1) ++
    (if (s.mem.read64 (w s 0 + 72)).toNat > 12 then [] else [plain base 56])

private theorem advancedReady {os : OS} {l : Load os.profile} {s : State}
    (r : Ready l s) : Ready l s.advancePC := r

theorem setup {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 28)
    (packet : s.mem.canRead (w s 1) 8 = true)
    (count : s.mem.canRead (w s 0 + 72) 8 = true) :
    Fragment l s (bodyEvents l.actualEntry s) [] (prepared l.actualEntry s) := by
  have r1 : Ready l (prepare1 s) := readyTransport ready rfl rfl
  have r2 : Ready l (prepare2 s) := readyTransport ready rfl rfl
  have r3 : Ready l (prepare3 s) := readyTransport ready rfl rfl
  have r4 : Ready l (prepare4 s) := readyTransport ready rfl rfl
  have r5 : Ready l (prepare5 s) := readyTransport ready rfl rfl
  have r6 : Ready l (prepare6 s) := readyTransport ready rfl rfl
  have p1 : (prepare1 s).pc = addr l.actualEntry 32 := advanceAt pc
  have p2 : (prepare2 s).pc = addr l.actualEntry 36 := advanceAt p1
  have p3 : (prepare3 s).pc = addr l.actualEntry 40 := advanceAt p2
  have p4 : (prepare4 s).pc = addr l.actualEntry 44 := advanceAt p3
  have p5 : (prepare5 s).pc = addr l.actualEntry 48 := advanceAt p4
  have p6 : (prepare6 s).pc = addr l.actualEntry 52 := advanceAt p5
  have step0 := moveRegisterExec ⟨7, by decide⟩ ready pc 21 0 startBodyDecodes.1
  have arg1 : w (prepare1 s) 1 = w s 1 := movedOther _ _ _ (by decide) _
  have zeroOffset : w s 1 + (0 : Word) = w s 1 := BitVec.add_zero _
  have step1 := readWordExec ⟨8, by decide⟩ r1 p1 22 1 0 startBodyDecodes.2.1 (by
    rw [arg1, zeroOffset]
    exact packet)
  have arg2 : w (prepare2 s) 2 = w s 2 :=
    (movedOther _ _ _ (by decide) _).trans (movedOther _ _ _ (by decide) _)
  have step2 := moveRegisterExec ⟨9, by decide⟩ r2 p2 26 2 startBodyDecodes.2.2.1
  have arg0a : w (prepare3 s) 21 = w s 0 :=
    (movedOther _ _ _ (by decide) _).trans
      ((movedOther _ _ _ (by decide) _).trans (movedSelf _ _ (by decide) _))
  have step3 := addConstantExec ⟨10, by decide⟩ r3 p3 23 (.gpr 21) 80 startBodyDecodes.2.2.2.1
  have arg0b : w (prepare4 s) 21 = w s 0 :=
    (movedOther _ _ _ (by decide) _).trans arg0a
  have step4 := readWordExec ⟨11, by decide⟩ r4 p4 24 21 72 startBodyDecodes.2.2.2.2.1 (by
    rw [arg0b]
    exact count)
  have step5 := compareConstantExec ⟨12, by decide⟩ r5 p5 24 12 startBodyDecodes.2.2.2.2.2.1
  have countReg : w (prepare5 s) 24 = s.mem.read64 (w s 0 + 72) := movedSelf _ _ (by decide) _
  have flagsAt : (prepare6 s).pstate = flags (s.mem.read64 (w s 0 + 72)) 12 := by
    change flags (w (prepare5 s) 24) 12 = _
    rw [countReg]
  have step6 := branch ⟨13, by decide⟩ r6 p6 .above 196 (s.mem.read64 (w s 0 + 72)) 12
    flagsAt startBodyDecodes.2.2.2.2.2.2.1
  rw [arg1, zeroOffset] at step1
  rw [arg2] at step2
  change Fragment l (prepare3 s) _ [] (moved (prepare3 s) 23 (w (prepare3 s) 21 + 80)) at step3
  rw [arg0a] at step3
  rw [arg0b] at step4
  have firstSteps : Fragment l s (bodyStartEvents l.actualEntry (w s 0) (w s 1)) []
      (if Condition.test (s.mem.read64 (w s 0 + 72)) 12 .above then
        (prepare6 s).setPC ((prepare6 s).pc + 196) else (prepare6 s).advancePC) :=
    (((((step0.append step1).append step2).append step3).append step4).append step5).append step6
  simp only [Condition.test, show (12 : Word).toNat = 12 from rfl, decide_eq_true_eq] at firstSteps
  by_cases large : (s.mem.read64 (w s 0 + 72)).toNat > 12
  · rw [if_pos large, p6] at firstSteps
    unfold bodyEvents prepared
    rw [if_pos large, if_pos large, List.append_nil]
    simpa only [addr, BitVec.add_assoc] using firstSteps
  · rw [if_neg large] at firstSteps
    have r7 : Ready l (prepare6 s).advancePC := advancedReady r6
    have p7 : (prepare6 s).advancePC.pc = addr l.actualEntry 56 := advanceAt p6
    have step7 := moveConstantExec ⟨14, by decide⟩ r7 p7 25 0 startBodyDecodes.2.2.2.2.2.2.2
    unfold bodyEvents prepared
    rw [if_neg large, if_neg large]
    exact firstSteps.append step7

theorem preparedPC (base : Address) (s : State) (pc : s.pc = addr base 28) :
    (prepared base s).pc = if (s.mem.read64 (w s 0 + 72)).toNat > 12 then
        addr base 248 else addr base 60 := by
  unfold prepared
  split
  · rfl
  · have p1 : (prepare1 s).pc = addr base 32 := advanceAt pc
    have p2 : (prepare2 s).pc = addr base 36 := advanceAt p1
    have p3 : (prepare3 s).pc = addr base 40 := advanceAt p2
    have p4 : (prepare4 s).pc = addr base 44 := advanceAt p3
    have p5 : (prepare5 s).pc = addr base 48 := advanceAt p4
    have h : (prepare6 s).pc = addr base 52 := advanceAt p5
    change (prepare6 s).pc + 4#64 + 4#64 = _
    rw [h]
    simp [addr, BitVec.add_assoc]

theorem preparedMemory (base : Address) (s : State) : (prepared base s).mem = s.mem := by
  unfold prepared
  split <;> rfl

theorem preparedStatus (base : Address) (s : State) : (prepared base s).status = s.status := by
  unfold prepared
  split <;> rfl

theorem preparedStack (base : Address) (s : State) : (prepared base s).sp = s.sp := by
  unfold prepared
  split <;> rfl

private theorem comparedRegister (s : State) (r : BitVec 5) :
    w (comparedConstant s 24 12).advancePC r = w s r := rfl

theorem initialScanRegisters (base : Address) (s : State)
    (legal : (s.mem.read64 (w s 0 + 72)).toNat ≤ 12) :
    w (prepared base s) 21 = w s 0 ∧
    w (prepared base s) 22 = s.mem.read64 (w s 1) ∧
    w (prepared base s) 23 = w s 0 + 80 ∧
    w (prepared base s) 24 = s.mem.read64 (w s 0 + 72) ∧
    w (prepared base s) 25 = 0 ∧
    w (prepared base s) 26 = w s 2 := by
  unfold prepared
  rw [if_neg (Nat.not_lt.mpr legal)]
  have prior (r : BitVec 5) : w (prepare6 s).advancePC r = w (prepare5 s) r :=
    comparedRegister (prepare5 s) r
  have readOther (r : BitVec 5) (h : r ≠ 25#5) :
      w (moved (prepare6 s).advancePC 25 0) r = w (prepare5 s) r :=
    (movedOther _ _ _ h _).trans (prior r)
  refine ⟨(readOther 21 (by decide)).trans ?_, (readOther 22 (by decide)).trans ?_,
    (readOther 23 (by decide)).trans ?_, (readOther 24 (by decide)).trans ?_,
    movedSelf _ _ (by decide) _, (readOther 26 (by decide)).trans ?_⟩
  · change w (moved (prepare4 s) 24 _) 21 = _
    rw [movedOther _ _ _ (by decide)]
    change w (moved (prepare3 s) 23 _) 21 = _
    rw [movedOther _ _ _ (by decide)]
    change w (moved (prepare2 s) 26 _) 21 = _
    rw [movedOther _ _ _ (by decide)]
    change w (moved (prepare1 s) 22 _) 21 = _
    rw [movedOther _ _ _ (by decide)]
    exact movedSelf _ _ (by decide) _
  · change w (moved (prepare4 s) 24 _) 22 = _
    rw [movedOther _ _ _ (by decide)]
    change w (moved (prepare3 s) 23 _) 22 = _
    rw [movedOther _ _ _ (by decide)]
    change w (moved (prepare2 s) 26 _) 22 = _
    rw [movedOther _ _ _ (by decide)]
    exact movedSelf _ _ (by decide) _
  · change w (moved (prepare4 s) 24 _) 23 = _
    rw [movedOther _ _ _ (by decide)]
    exact movedSelf _ _ (by decide) _
  · exact movedSelf _ _ (by decide) _
  · change w (moved (prepare4 s) 24 _) 26 = _
    rw [movedOther _ _ _ (by decide)]
    change w (moved (prepare3 s) 23 _) 26 = _
    rw [movedOther _ _ _ (by decide)]
    exact movedSelf _ _ (by decide) _

end Quic.RecvPN.ARM64
