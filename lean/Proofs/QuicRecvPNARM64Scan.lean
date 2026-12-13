import Proofs.QuicRecvPNARM64Registers

namespace Quic.RecvPN.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

inductive Fragment {os : OS} (l : Load os.profile) : State → List Access → List Call → State → Prop where
  | done (s : State) : Fragment l s [] [] s
  | step {s t : State} {i : Instr} {text : Slice} {es : List Access} {cs : List Call}
      (live : s.status = .Running) (nonreturn : s.pc ≠ retPC l)
      (loaded : fetch l s = some (text, i))
      (scalar : ScalarFrame i)
      (tail : Fragment l ((slice l text).evalInst i s) es cs t) :
      Fragment l s (observe i s :: es) (callsAt l i s ((slice l text).evalInst i s) ++ cs) t

theorem Fragment.append {os : OS} {l : Load os.profile} {s t u : State}
    {es fs : List Access} {cs ds : List Call}
    (first : Fragment l s es cs t) (last : Fragment l t fs ds u) :
    Fragment l s (es ++ fs) (cs ++ ds) u := by
  induction first with
  | done => exact last
  | step live nonreturn fetched scalar _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Fragment.step live nonreturn fetched scalar (ih last)

theorem Fragment.finish {os : OS} {l : Load os.profile} {s t u : State}
    {es fs : List Access} {cs ds : List Call}
    (first : Fragment l s es cs t) (last : Executes l t fs ds u) :
    Executes l s (es ++ fs) (cs ++ ds) u := by
  induction first with
  | done => exact last
  | step live nonreturn fetched _ _ ih =>
    simpa only [List.cons_append, List.append_assoc] using Executes.step live nonreturn fetched (ih last)

theorem Fragment.keepsDormant {os : OS} {l : Load os.profile} {s t : State}
    {es cs} (run : Fragment l s es cs t) : KeepsDormant s t := by
  induction run with
  | done => exact KeepsDormant.refl _
  | @step s t i text es cs _ _ _ scalar _ ih => exact (scalarKeepsDormant (slice l text) i s scalar).trans ih

def Ready {os : OS} (l : Load os.profile) (s : State) : Prop :=
  HasImage l.actualEntry (Linked.recvCode os.profile) s.mem ∧ s.status = .Running ∧
    ∀ j : Fin 70, addr l.actualEntry (4 * j.val) ≠ retPC l

theorem readyTransport {os : OS} {l : Load os.profile} {s t : State}
    (ready : Ready l s) (memory : t.mem = s.mem) (status : t.status = s.status) : Ready l t :=
  ⟨memory.symm ▸ ready.1, status.symm ▸ ready.2.1, ready.2.2⟩

def instAt (i : Fin 70) : Option Instr :=
  Arm64.decode (words Linked.recvARM)[i]

theorem recvScalar (site : Fin 70) {i : Instr} (decoded : instAt site = some i) :
    ScalarFrame i := by
  have certificate : ∀ j : Fin 70, ((instAt j).map fun instr => decide (ScalarFrame instr)) = some true := by
    decide +kernel
  have h := certificate site
  rw [decoded] at h
  exact of_decide_eq_true (Option.some.inj h)

theorem fetchRecv {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (i : Fin 70) (pc : s.pc = addr l.actualEntry (4 * i.val))
    {inst : Instr} (decoded : instAt i = some inst) : fetch l s = some (.recv, inst) := by
  unfold fetch
  have codeEq : Linked.recvCode os.profile = Linked.recvARM := by cases os <;> rfl
  have sitesEq : (Linked.recvCode os.profile).starts = (List.range 70).map (4 * ·) := by cases os <;> rfl
  have found : fetchAt l.actualEntry (Linked.recvCode os.profile) s = some inst := by
    rw [fetchInstruction ready.1 ⟨i.val, by cases os <;> exact i.isLt⟩ _ _ pc]
    · simpa only [codeEq, instAt] using decoded
    · rw [sitesEq]
      exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    · change 4 * i.val < 2^64
      have hi := i.isLt
      omega
  rw [found]
  rfl

def plain (base : Address) (off : Nat) : Access :=
  let pc := addr base off
  ⟨pc, pc, 4, none, none⟩

def pairRead (base : Address) (off : Nat) (p : Address) : Access :=
  let pc := addr base off
  ⟨pc, pc, 4, some (p,16), none⟩

def flags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem carry (a b : Word) : (flags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have value : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, value]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem addWord (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

def slotPointer (s : State) : Address :=
  s.readReg64 (.gpr 23) + (s.readReg64 (.gpr 25) <<< (4 : Nat))

def headCmp : Instr := .addSubShift .W64 .SUBS .xzr (.gpr 25) (.gpr 24) .LSL 0
def headBranch : Instr := .bCond .CS 132
def headAddr : Instr := .addSubShift .W64 .ADD (.gpr 9) (.gpr 23) (.gpr 25) .LSL 4
def headLoad : Instr := .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 9) 0)

def scanChecked (s : State) : State :=
  (s.setPState (flags (s.readReg64 (.gpr 25)) (s.readReg64 (.gpr 24)))).advancePC

private theorem evalCmp (p : Program) (s : State) :
    p.evalInst headCmp s = scanChecked s := by
  simp [headCmp, scanChecked, flags, Program.evalInst, execInstWithSvc, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, State.writeReg64]

private theorem evalBranch (p : Program) (s : State) :
    p.evalInst headBranch (scanChecked s) =
      if (s.readReg64 (.gpr 24)).toNat ≤ (s.readReg64 (.gpr 25)).toNat then
        (scanChecked s).setPC ((scanChecked s).pc + 132)
      else (scanChecked s).advancePC := by
  simp [headBranch, scanChecked, Program.evalInst, execInstWithSvc,
    ConditionHolds, carry, State.setPState, State.advancePC, State.setPC]

private theorem evalAddress (p : Program) (s : State) :
    p.evalInst headAddr s = (s.writeReg64 (.gpr 9) (slotPointer s)).advancePC := by
  simp [headAddr, slotPointer, Program.evalInst, execInstWithSvc, evalAddSub, addWord,
    State.readReg, State.writeReg, shiftVal, shift64]

private theorem evalPair (p : Program) (s : State) (ptr : Address)
    (atPointer : s.readReg64 (.gpr 9) = ptr)
    (lo : s.mem.canRead ptr 8 = true) (hi : s.mem.canRead (ptr + 8) 8 = true) :
    p.evalInst headLoad s = ((s.writeReg64 (.gpr 10) (s.mem.read64 ptr)).writeReg64
      (.gpr 11) (s.mem.read64 (ptr + 8))).advancePC := by
  simp [headLoad, Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, State.writeReg]
  rw [show s.readReg64 (.gpr 9#5) = ptr from atPointer, lo, show s.mem.canRead (ptr + 8#64) 8 = true from hi]
  rfl

theorem exhausted {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 60)
    (endOfRanges : (s.readReg64 (.gpr 24)).toNat ≤ (s.readReg64 (.gpr 25)).toNat) :
    Fragment l s [plain l.actualEntry 60, plain l.actualEntry 64] []
      ((scanChecked s).setPC (addr l.actualEntry 196)) := by
  have cmpPC : (scanChecked s).pc = addr l.actualEntry 64 := by
    simp [scanChecked, State.advancePC, State.setPState, pc, addr, BitVec.add_assoc]
  have memoryQ : (scanChecked s).mem = s.mem := rfl
  have statusQ : (scanChecked s).status = s.status := rfl
  have readyQ := readyTransport ready memoryQ statusQ
  have atCmp : fetch l s = some (.recv, headCmp) := fetchRecv ready ⟨15, by decide⟩ pc (by decide +kernel)
  have atBranch : fetch l (scanChecked s) = some (.recv, headBranch) :=
    fetchRecv readyQ ⟨16, by decide⟩ cmpPC (by decide +kernel)
  have first := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 ⟨15, by decide⟩) atCmp
    (recvScalar ⟨15, by decide⟩ (by decide +kernel))
    (by rw [show (slice l .recv).evalInst headCmp s = scanChecked s from evalCmp _ _]
        exact Fragment.done _)
  have second := Fragment.step readyQ.2.1 (cmpPC.symm ▸ readyQ.2.2 ⟨16, by decide⟩)
    atBranch (recvScalar ⟨16, by decide⟩ (by decide +kernel)) (Fragment.done _)
  have execBranch : (slice l .recv).evalInst headBranch (scanChecked s) =
      (scanChecked s).setPC (addr l.actualEntry 196) := by
    rw [evalBranch, if_pos endOfRanges, cmpPC]
    congr 1
    simp [addr, BitVec.add_assoc]
  rw [execBranch] at second
  simpa [callsAt, observe, headCmp, headBranch, plain, pc, cmpPC] using first.append second

theorem present {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 60)
    (inRanges : (s.readReg64 (.gpr 25)).toNat < (s.readReg64 (.gpr 24)).toNat)
    (lo : s.mem.canRead (slotPointer s) 8 = true)
    (hi : s.mem.canRead (slotPointer s + 8) 8 = true) :
    ∃ t, Fragment l s [plain l.actualEntry 60, plain l.actualEntry 64,
      plain l.actualEntry 68, pairRead l.actualEntry 72 (slotPointer s)] [] t ∧
      t.pc = addr l.actualEntry 76 ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.readReg64 (.gpr 9) = slotPointer s ∧
      t.readReg64 (.gpr 10) = s.mem.read64 (slotPointer s) ∧
      t.readReg64 (.gpr 11) = s.mem.read64 (slotPointer s + 8) ∧
      (∀ reg : BitVec 5, reg ≠ 9 → reg ≠ 10 → reg ≠ 11 →
        t.regs.read reg = s.regs.read reg) := by
  let c := scanChecked s
  let k := c.advancePC
  let a := (k.writeReg64 (.gpr 9) (slotPointer s)).advancePC
  let t := ((a.writeReg64 (.gpr 10) (s.mem.read64 (slotPointer s))).writeReg64
    (.gpr 11) (s.mem.read64 (slotPointer s + 8))).advancePC
  have cPC : c.pc = addr l.actualEntry 64 := by
    simp [c, scanChecked, State.advancePC, State.setPState, pc, addr, BitVec.add_assoc]
  have kPC : k.pc = addr l.actualEntry 68 := by
    simp [k, State.advancePC, cPC, addr, BitVec.add_assoc]
  have aPC : a.pc = addr l.actualEntry 72 := by
    simp [a, State.advancePC, State.writeReg64, kPC, addr, BitVec.add_assoc]
  have tPC : t.pc = addr l.actualEntry 76 := by
    simp [t, State.advancePC, State.writeReg64, aPC, addr, BitVec.add_assoc]
  have cReady : Ready l c := readyTransport ready rfl rfl
  have kReady : Ready l k := readyTransport ready rfl rfl
  have aReady : Ready l a := readyTransport ready rfl rfl
  have ptr : a.readReg64 (.gpr 9) = slotPointer s := by
    simp [a, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  have cStep : (slice l .recv).evalInst headCmp s = c := evalCmp _ _
  have kStep : (slice l .recv).evalInst headBranch c = k := by
    rw [evalBranch, if_neg (by omega : ¬ (s.readReg64 (.gpr 24)).toNat ≤ (s.readReg64 (.gpr 25)).toNat)]
  have aStep : (slice l .recv).evalInst headAddr k = a := evalAddress _ _
  have tStep : (slice l .recv).evalInst headLoad a = t := evalPair _ _ _ ptr lo hi
  have atCmp := fetchRecv ready ⟨15, by decide⟩ pc (by decide +kernel : instAt _ = some headCmp)
  have atBr := fetchRecv cReady ⟨16, by decide⟩ cPC (by decide +kernel : instAt _ = some headBranch)
  have atAddr := fetchRecv kReady ⟨17, by decide⟩ kPC (by decide +kernel : instAt _ = some headAddr)
  have atLoad := fetchRecv aReady ⟨18, by decide⟩ aPC (by decide +kernel : instAt _ = some headLoad)
  have f1 : Fragment l s [observe headCmp s] [] c :=
    .step ready.2.1 (pc.symm ▸ ready.2.2 ⟨15, by decide⟩) atCmp (by decide) (by rw [cStep]; exact .done _)
  have f2 : Fragment l c [observe headBranch c] [] k :=
    .step cReady.2.1 (cPC.symm ▸ cReady.2.2 ⟨16, by decide⟩) atBr (by decide) (by rw [kStep]; exact .done _)
  have f3 : Fragment l k [observe headAddr k] [] a :=
    .step kReady.2.1 (kPC.symm ▸ kReady.2.2 ⟨17, by decide⟩) atAddr (by decide) (by rw [aStep]; exact .done _)
  have f4 : Fragment l a [observe headLoad a] [] t :=
    .step aReady.2.1 (aPC.symm ▸ aReady.2.2 ⟨18, by decide⟩) atLoad (by decide) (by rw [tStep]; exact .done _)
  refine ⟨t, ?_, tPC, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have atSlot : a.readReg64 (.gpr 9#5) = slotPointer s := ptr
    simpa [plain, pairRead, observe, headCmp, headBranch, headAddr, headLoad,
      evalAddrMode, pc, cPC, kPC, aPC, atSlot] using f1.append (f2.append (f3.append f4))
  · simp [t, a, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [t, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [t, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro reg h9 h10 h11
    change reg ≠ 9#5 at h9
    change reg ≠ 10#5 at h10
    change reg ≠ 11#5 at h11
    simp [t, a, k, c, scanChecked, State.advancePC, State.setPState,
      State.writeReg64, RegFile.read, RegFile.write, h9, h10, h11]

end Quic.RecvPN.ARM64
