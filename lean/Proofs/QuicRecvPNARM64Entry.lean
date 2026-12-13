import Proofs.QuicRecvPNARM64Branch
import Proofs.QuicRecvPNGeometry

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000

theorem loadedReady {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) : Ready l s.machine := by
  refine ⟨loaded.recvText, loaded.running, fun j => ?_⟩
  apply receiverNotReturn loaded.geom
  have bound := j.isLt
  have length : (Linked.recvCode os.profile).bytes.length = 280 := by cases os <;> decide
  rw [length]
  omega

theorem frameBytes {os : OS} : privateStackSize os.profile = 112 := by
  cases os <;> rfl

theorem frameAligned {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) :
    ((localStack os.profile s.machine.sp).base.toNat % 16 = 0) := by
  have base := loaded.geom.stackBase
  have aligned := loaded.geom.stackAligned
  have notX86 : x86Profile os.profile = false := by cases os <;> rfl
  rw [frameBytes] at base
  rw [notX86] at aligned
  simp only [localStack, stackRegion, frameBytes]
  change (s.machine.sp - 112#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (by exact base)]
  change (s.machine.sp.toNat - 112) % 16 = 0
  have split : s.machine.sp.toNat - 112 + 112 = s.machine.sp.toNat := Nat.sub_add_cancel base
  have modulo := congrArg (fun n : Nat => n % 16) split
  simpa [Nat.add_mod, aligned] using modulo

theorem frameWritable {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {off : Nat} (bound : off + 8 ≤ 112) :
    s.machine.mem.canWrite (addr (localStack os.profile s.machine.sp).base off) 8 = true :=
  loaded.write _ _ (Or.inl rfl) (Or.inr (Or.inr (stackPayloadFits loaded.geom (by decide)
    (by rw [frameBytes]; exact bound))))

theorem frameReadable {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {off : Nat} (bound : off + 8 ≤ 112) :
    s.machine.mem.canRead (addr (localStack os.profile s.machine.sp).base off) 8 = true := by
  apply loaded.read _ _ (Or.inl rfl)
  apply Or.inr
  apply Or.inr
  apply fitsAt (loaded.geom.valid _ (by simp)) (by decide)
  change off + 8 ≤ privateStackSize os.profile + os.profile.stack
  rw [frameBytes]
  omega

def firstSave : Instr := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-112))

def firstSaved (s : State) : State :=
  let frame := s.sp - 112
  ((s.setMem ((s.mem.write64 frame (s.readReg64 (.gpr 29))).write64
    (frame + 8) (s.readReg64 .lr))).writeReg64 .sp frame).advancePC

private theorem spAlignedOfMod (s : State) (h : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  change (s.sp &&& 15#64 == 0#64) = true
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change s.sp.toNat &&& 15 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod s.sp.toNat 4]
  exact h

private theorem firstSaveEval (p : Program) (s : State)
    (aligned : s.spAligned = true) (lo : s.mem.canWrite (s.sp - 112) 8 = true)
    (hi : s.mem.canWrite (s.sp - 112 + 8) 8 = true) :
    p.evalInst firstSave s = firstSaved s := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-112#64)) 8 &&
    s.mem.canWrite (s.sp + (-112#64) + 8#64) 8) then _ else _) = _
  change s.mem.canWrite (s.sp - 112#64) 8 = true at lo
  change s.mem.canWrite (s.sp - 112#64 + 8#64) 8 = true at hi
  rw [← BitVec.sub_eq_add_neg, lo, hi]
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false]
  simp only [firstSaved, Memory.writeSized, BitVec.sub_eq_add_neg, State.readReg64]
  rfl

theorem firstSaveExecuted {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) :
    Fragment l s.machine [⟨l.actualEntry, l.actualEntry, 4, none,
      some ((localStack os.profile s.machine.sp).base, 16)⟩] [] (firstSaved s.machine) := by
  have ready := loadedReady loaded
  let site : Fin 70 := ⟨0, by decide⟩
  have pc : s.machine.pc = addr l.actualEntry (4 * site.val) := by
    simpa [site, addr] using loaded.start
  have aligned := loaded.geom.stackAligned
  have notX86 : x86Profile os.profile = false := by cases os <;> rfl
  rw [notX86] at aligned
  have lo := frameWritable loaded (off := 0) (by decide)
  have hi := frameWritable loaded (off := 8) (by decide)
  simp [localStack, stackRegion, frameBytes, addr] at lo hi
  have executed := Fragment.step loaded.running (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc (by decide +kernel : instAt site = some firstSave))
    (recvScalar site (by decide +kernel : instAt site = some firstSave)) (Fragment.done ((slice l .recv).evalInst firstSave s.machine))
  rw [firstSaveEval _ _ (spAlignedOfMod _ aligned) lo hi] at executed
  simpa [callsAt, observe, firstSave, evalAddrMode, loaded.start, localStack, stackRegion, frameBytes,
    BitVec.sub_eq_add_neg] using executed

def offsetSave (a b : BitVec 5) (off : Word) : Instr :=
  .stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)

def offsetSaved (s : State) (a b : BitVec 5) (off : Word) : State :=
  let p := s.sp + off
  (s.setMem ((s.mem.write64 p (s.readReg64 (.gpr a))).write64
    (p + 8#64) (s.readReg64 (.gpr b)))).advancePC

theorem offsetSaveExec {os : OS} {l : Load os.profile} {s : State}
    (site : Fin 70) (ready : Ready l s) (pc : s.pc = addr l.actualEntry (4 * site.val))
    (a b : BitVec 5) (off : Word) (decoded : instAt site = some (offsetSave a b off))
    (aligned : s.spAligned = true) (lo : s.mem.canWrite (s.sp + off) 8 = true)
    (hi : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Fragment l s [⟨s.pc, s.pc, 4, none, some (s.sp + off, 16)⟩] []
      (offsetSaved s a b off) := by
  have eval : (slice l .recv).evalInst (offsetSave a b off) s = offsetSaved s a b off := by
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8#64) 8)
      then _ else _) = _
    rw [lo, hi]
    rfl
  have executed := Fragment.step ready.2.1 (pc.symm ▸ ready.2.2 site)
    (fetchRecv ready site pc decoded) (recvScalar site decoded) (Fragment.done ((slice l .recv).evalInst (offsetSave a b off) s))
  rw [eval] at executed
  simpa [callsAt, observe, offsetSave, evalAddrMode, State.readReg64] using executed

theorem frameSavesDecode :
    instAt ⟨2, by decide⟩ = some (offsetSave 19 20 16) ∧
    instAt ⟨3, by decide⟩ = some (offsetSave 21 22 32) ∧
    instAt ⟨4, by decide⟩ = some (offsetSave 23 24 48) ∧
    instAt ⟨5, by decide⟩ = some (offsetSave 25 26 64) ∧
    instAt ⟨6, by decide⟩ = some (offsetSave 27 28 80) := by decide +kernel

def setFramePointer : Instr := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false

theorem framePointerExecuted {os : OS} {l : Load os.profile} {s : State}
    (ready : Ready l s) (pc : s.pc = addr l.actualEntry 4) :
    Fragment l s [plain l.actualEntry 4] [] ((s.writeReg64 (.gpr 29) s.sp).advancePC) := by
  apply neutralStep ⟨1, by decide⟩ ready pc (i := setFramePointer) (by decide +kernel)
  · simp [setFramePointer, Program.evalInst, execInstWithSvc, State.readReg,
      State.readReg64, State.writeReg, evalAddSub, AddWithCarry64]
  · simp [setFramePointer, observe, plain, pc]
  · rfl

private theorem write8Permission (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases same : a = p
  · subst a
    cases h : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, h]
    | some c =>
      cases c with
      | mk permission byte =>
        cases permission <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.perm, Memory.write8, same]

theorem write64Permission (m : Memory) (p a : Address) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by
  simp only [Memory.write64, write8Permission]

theorem write64Permissions (m : Memory) (p a : Address) (v : Word) (len : Nat)
    (accepts : Option Perm → Bool) :
    (m.write64 p v).allPerm accepts a len = m.allPerm accepts a len := by
  induction len generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, write64Permission, ih]

theorem write64StableCell (m : Memory) (p a : Address) (v : Word)
    (apart : ∀ k < 8, a ≠ addr p k) : (m.write64 p v).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  change a ≠ p + 0#64 at h0
  change a ≠ p + 1#64 at h1
  change a ≠ p + 2#64 at h2
  change a ≠ p + 3#64 at h3
  change a ≠ p + 4#64 at h4
  change a ≠ p + 5#64 at h5
  change a ≠ p + 6#64 at h6
  change a ≠ p + 7#64 at h7
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

theorem wordBytes (code : Linked.Code) : (words code).length = code.bytes.length / 4 := by
  simp [words]

theorem write64KeepsImage {base : Address} {code : Linked.Code} {m : Memory}
    (image : HasImage base code m) {p : Address} (value : Word)
    (apart : ∀ i < code.bytes.length, ∀ j < 8, addr base i ≠ addr p j) :
    HasImage base code (m.write64 p value) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := image i
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, write64Permissions] using executable
  · let q := addr base (4 * i.val)
    have same (k : Nat) (hk : k < 4) :
        (m.write64 p value).cells (addr q k) = m.cells (addr q k) := by
      apply write64StableCell
      intro j hj
      rw [adjacentAdd]
      have iLt : i.val < code.bytes.length / 4 := Nat.lt_of_lt_of_eq i.isLt (wordBytes code)
      exact apart _ (by omega) j hj
    change (m.write64 p value).read32 q = (words code)[i]
    have c0 := same 0 (by decide)
    have c1 := same 1 (by decide)
    have c2 := same 2 (by decide)
    have c3 := same 3 (by decide)
    change (m.write64 p value).cells (q + 0#64) = m.cells (q + 0#64) at c0
    change (m.write64 p value).cells (q + 1#64) = m.cells (q + 1#64) at c1
    change (m.write64 p value).cells (q + 2#64) = m.cells (q + 2#64) at c2
    change (m.write64 p value).cells (q + 3#64) = m.cells (q + 3#64) at c3
    change m.read32 q = (words code)[i] at word
    simpa only [Memory.read32, Memory.read8, c0, c1, c2, c3] using word

theorem writeStackKeepsImage {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (code : Linked.Code) (base : Address)
    (member : (⟨base, code.bytes.length⟩ : Region) ∈ codeRegions l)
    {m : Memory} (image : HasImage base code m) {off : Nat}
    (bound : off + 8 ≤ privateStackSize os.profile) (value : Word) :
    HasImage base code (m.write64 (addr (localStack os.profile s.machine.sp).base off) value) := by
  apply write64KeepsImage image value
  intro i inside j hj
  rw [adjacentAdd]
  exact stackByteApart loaded.geom member bound inside j hj

structure FrameReady {os : OS} (l : Load os.profile) (initial : Guest) (q : State) : Prop where
  text : Ready l q
  atFrame : q.sp = (localStack os.profile initial.machine.sp).base
  write : ∀ a, q.mem.canWrite a 8 = initial.machine.mem.canWrite a 8

private theorem initialFrameReady {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) : FrameReady l s (firstSaved s.machine) := by
  let fp := (localStack os.profile s.machine.sp).base
  have same : fp = s.machine.sp - 112 := by simp [fp, localStack, stackRegion, frameBytes]
  let m := (s.machine.mem.write64 (addr fp 0) (s.machine.readReg64 (.gpr 29))).write64
    (addr fp 8) (s.machine.readReg64 .lr)
  have memEq : (firstSaved s.machine).mem = m := by
    simp [firstSaved, m, same, addr, State.setMem, State.writeReg64, State.advancePC]
  refine ⟨⟨?_, loaded.running, (loadedReady loaded).2.2⟩, same.symm, ?_⟩
  · rw [memEq]
    have member : (⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩ : Region) ∈
        codeRegions l := by simp [codeRegions]
    exact writeStackKeepsImage loaded _ _ member
      (writeStackKeepsImage loaded _ _ member loaded.recvText (by rw [frameBytes]; decide) _)
      (by rw [frameBytes]; decide) _
  · intro a
    rw [memEq]
    simp only [m, Memory.canWrite, write64Permissions]

private theorem savedFrameReady {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q : State} (fr : FrameReady l s q) (a b : BitVec 5)
    {off : Nat} (bound : off + 16 ≤ 112) :
    FrameReady l s (offsetSaved q a b (BitVec.ofNat 64 off)) := by
  let fp := (localStack os.profile s.machine.sp).base
  let m := (q.mem.write64 (addr fp off) (q.readReg64 (.gpr a))).write64
    (addr fp (off + 8)) (q.readReg64 (.gpr b))
  have memEq : (offsetSaved q a b (BitVec.ofNat 64 off)).mem = m := by
    change ((q.mem.write64 (q.sp + BitVec.ofNat 64 off) (q.readReg64 (.gpr a))).write64
      (q.sp + BitVec.ofNat 64 off + 8#64) (q.readReg64 (.gpr b))) = m
    simp [m, addr, fr.atFrame, fp, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨⟨?_, fr.text.2.1, fr.text.2.2⟩, fr.atFrame, ?_⟩
  · rw [memEq]
    have member : (⟨l.actualEntry, (Linked.recvCode os.profile).bytes.length⟩ : Region) ∈
        codeRegions l := by simp [codeRegions]
    exact writeStackKeepsImage loaded _ _ member
      (writeStackKeepsImage loaded _ _ member fr.text.1 (by rw [frameBytes]; omega) _)
      (by rw [frameBytes]; omega) _
  · intro p
    rw [memEq]
    simpa only [m, Memory.canWrite, write64Permissions] using fr.write p

def stackSaveEvent (base fp : Address) (atCode atFrame : Nat) : Access :=
  let pc := addr base atCode
  ⟨pc, pc, 4, none, some (addr fp atFrame, 16)⟩

private theorem frameSave {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {q : State} (fr : FrameReady l s q)
    (site : Fin 70) (pc : q.pc = addr l.actualEntry (4 * site.val))
    (a b : BitVec 5) (off : Nat) (bound : off + 16 ≤ 112)
    (decoded : instAt site = some (offsetSave a b (BitVec.ofNat 64 off))) :
    Fragment l q [stackSaveEvent l.actualEntry (localStack os.profile s.machine.sp).base
      (4 * site.val) off] [] (offsetSaved q a b (BitVec.ofNat 64 off)) := by
  have aligned : q.spAligned = true := spAlignedOfMod q (fr.atFrame.symm ▸ frameAligned loaded)
  have lo : q.mem.canWrite (q.sp + BitVec.ofNat 64 off) 8 = true := by
    rw [fr.write, fr.atFrame]
    exact frameWritable loaded (by omega)
  have hi : q.mem.canWrite (q.sp + BitVec.ofNat 64 off + 8#64) 8 = true := by
    rw [fr.write, fr.atFrame]
    simpa only [addr, BitVec.ofNat_add, BitVec.add_assoc] using frameWritable loaded
      (off := off + 8) (by omega)
  simpa [stackSaveEvent, addr, pc, fr.atFrame] using
    offsetSaveExec site fr.text pc a b (BitVec.ofNat 64 off) decoded aligned lo hi

def prologueEvents (base fp : Address) : List Access :=
  [stackSaveEvent base fp 0 0, plain base 4,
   stackSaveEvent base fp 8 16, stackSaveEvent base fp 12 32,
   stackSaveEvent base fp 16 48, stackSaveEvent base fp 20 64,
   stackSaveEvent base fp 24 80]

def frameRegister : Nat → Reg
  | 0 => .gpr 29
  | 1 => .lr
  | i + 2 => .gpr (BitVec.ofNat 5 (i + 19))

def frameSaveWords (s : State) : List (Nat × Word) :=
  (List.range 12).map fun i => (8 * i, s.readReg64 (frameRegister i))

def frameSavedMemory (s : State) : Memory :=
  (frameSaveWords s).foldl (fun m (offset, value) =>
    m.write64 (addr (s.sp - 112) offset) value) s.mem

private theorem initialRegs (s : State) : (firstSaved s).regs = s.regs := rfl

private theorem stageRegs (s : State) (a b : BitVec 5) (off : Word) :
    (offsetSaved s a b off).regs = s.regs := rfl

private theorem framePointerOther (s : State) (r : BitVec 5) (different : r ≠ 29#5) :
    ((s.writeReg64 (.gpr 29) s.sp).advancePC).regs.read r = s.regs.read r := by
  simp [State.writeReg64, State.advancePC, RegFile.read, RegFile.write, different]

theorem prologue {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) :
    ∃ q, Fragment l s.machine
      (prologueEvents l.actualEntry (localStack os.profile s.machine.sp).base) [] q ∧
      FrameReady l s q ∧ q.pc = addr l.actualEntry 28 ∧ q.mem = frameSavedMemory s.machine ∧
      (∀ r : BitVec 5, r ≠ 29#5 → q.regs.read r = s.machine.regs.read r) := by
  let q1 := firstSaved s.machine
  have fr1 : FrameReady l s q1 := initialFrameReady loaded
  have pc1 : q1.pc = addr l.actualEntry 4 := by
    change s.machine.pc + 4#64 = _
    rw [loaded.start]
    rfl
  let q2 := (q1.writeReg64 (.gpr 29) q1.sp).advancePC
  have fr2 : FrameReady l s q2 := ⟨readyTransport fr1.text rfl rfl, fr1.atFrame, fr1.write⟩
  have pc2 : q2.pc = addr l.actualEntry 8 := by
    change q1.pc + 4#64 = _
    rw [pc1]
    simp [addr, BitVec.add_assoc]
  have step0 := firstSaveExecuted loaded
  have step1 := framePointerExecuted fr1.text pc1
  let q3 := offsetSaved q2 19 20 16
  have step2 := frameSave loaded fr2 ⟨2, by decide⟩ pc2 19 20 16 (by decide)
    frameSavesDecode.1
  have fr3 : FrameReady l s q3 := savedFrameReady loaded fr2 19 20
    (off := 16) (by decide)
  have pc3 : q3.pc = addr l.actualEntry 12 := by
    change q2.pc + 4#64 = _
    rw [pc2]
    simp [addr, BitVec.add_assoc]
  let q4 := offsetSaved q3 21 22 32
  have step3 := frameSave loaded fr3 ⟨3, by decide⟩ pc3 21 22 32 (by decide)
    frameSavesDecode.2.1
  have fr4 : FrameReady l s q4 := savedFrameReady loaded fr3 21 22
    (off := 32) (by decide)
  have pc4 : q4.pc = addr l.actualEntry 16 := by
    change q3.pc + 4#64 = _
    rw [pc3]
    simp [addr, BitVec.add_assoc]
  let q5 := offsetSaved q4 23 24 48
  have step4 := frameSave loaded fr4 ⟨4, by decide⟩ pc4 23 24 48 (by decide)
    frameSavesDecode.2.2.1
  have fr5 : FrameReady l s q5 := savedFrameReady loaded fr4 23 24
    (off := 48) (by decide)
  have pc5 : q5.pc = addr l.actualEntry 20 := by
    change q4.pc + 4#64 = _
    rw [pc4]
    simp [addr, BitVec.add_assoc]
  let q6 := offsetSaved q5 25 26 64
  have step5 := frameSave loaded fr5 ⟨5, by decide⟩ pc5 25 26 64 (by decide)
    frameSavesDecode.2.2.2.1
  have fr6 : FrameReady l s q6 := savedFrameReady loaded fr5 25 26
    (off := 64) (by decide)
  have pc6 : q6.pc = addr l.actualEntry 24 := by
    change q5.pc + 4#64 = _
    rw [pc5]
    simp [addr, BitVec.add_assoc]
  let q7 := offsetSaved q6 27 28 80
  have step6 := frameSave loaded fr6 ⟨6, by decide⟩ pc6 27 28 80 (by decide)
    frameSavesDecode.2.2.2.2
  have fr7 : FrameReady l s q7 := savedFrameReady loaded fr6 27 28
    (off := 80) (by decide)
  have pc7 : q7.pc = addr l.actualEntry 28 := by
    change q6.pc + 4#64 = _
    rw [pc6]
    simp [addr, BitVec.add_assoc]
  refine ⟨q7, ?_, fr7, pc7, ?_, ?_⟩
  · have whole := (((((step0.append step1).append step2).append step3).append step4).append step5).append step6
    simpa [prologueEvents, stackSaveEvent, addr] using whole
  · have base : (localStack os.profile s.machine.sp).base = s.machine.sp - 112 := by
      simp [localStack, stackRegion, frameBytes]
    have raw (a : State) (r : BitVec 5) (other : r ≠ 29#5) :
        ((a.writeReg64 (.gpr 29) a.sp).advancePC).readReg64 (.gpr r) = a.readReg64 (.gpr r) := by
      simp only [State.readReg64, framePointerOther _ _ other]
    have original (r : BitVec 5) (other : r ≠ 29#5) :
        q2.readReg64 (.gpr r) = s.machine.readReg64 (.gpr r) :=
      raw q1 r other
    have stack (q : State) (hm : FrameReady l s q) : q.sp = s.machine.sp - 112 :=
      hm.atFrame.trans base
    have slot (q : State) (a b : BitVec 5) (off : Nat) (hm : FrameReady l s q)
        (regs : q.regs = q2.regs) (na : a ≠ 29#5) (nb : b ≠ 29#5) :
        (offsetSaved q a b (BitVec.ofNat 64 off)).mem =
          (q.mem.write64 (addr (s.machine.sp - 112) off) (s.machine.readReg64 (.gpr a))).write64
            (addr (s.machine.sp - 112) (off + 8)) (s.machine.readReg64 (.gpr b)) := by
      have same (r : BitVec 5) : q.readReg64 (.gpr r) = q2.readReg64 (.gpr r) := by
        simp only [State.readReg64, regs]
      change (q.mem.write64 (q.sp + BitVec.ofNat 64 off) (q.readReg64 (.gpr a))).write64
        (q.sp + BitVec.ofNat 64 off + 8#64) (q.readReg64 (.gpr b)) = _
      rw [stack q hm, same a, same b, original a na, original b nb]
      simp [addr, BitVec.ofNat_add, BitVec.add_assoc]
    have m2 : q2.mem =
        (s.machine.mem.write64 (addr (s.machine.sp - 112) 0) (s.machine.readReg64 (.gpr 29))).write64
          (addr (s.machine.sp - 112) 8) (s.machine.readReg64 .lr) := by
      simp only [q2, q1, firstSaved, addr, State.writeReg64, State.advancePC, State.setMem]
      simp
    have m3 : q3.mem =
        (q2.mem.write64 (addr (s.machine.sp - 112) 16) (s.machine.readReg64 (.gpr 19))).write64
          (addr (s.machine.sp - 112) 24) (s.machine.readReg64 (.gpr 20)) :=
      slot q2 19 20 16 fr2 rfl (by decide) (by decide)
    have r3 : q3.regs = q2.regs :=
      stageRegs q2 19 20 16
    have m4 : q4.mem =
        (q3.mem.write64 (addr (s.machine.sp - 112) 32) (s.machine.readReg64 (.gpr 21))).write64
          (addr (s.machine.sp - 112) 40) (s.machine.readReg64 (.gpr 22)) :=
      slot q3 21 22 32 fr3 r3 (by decide) (by decide)
    have r4 : q4.regs = q2.regs :=
      (stageRegs q3 21 22 32).trans r3
    have m5 : q5.mem =
        (q4.mem.write64 (addr (s.machine.sp - 112) 48) (s.machine.readReg64 (.gpr 23))).write64
          (addr (s.machine.sp - 112) 56) (s.machine.readReg64 (.gpr 24)) :=
      slot q4 23 24 48 fr4 r4 (by decide) (by decide)
    have r5 : q5.regs = q2.regs :=
      (stageRegs q4 23 24 48).trans r4
    have m6 : q6.mem =
        (q5.mem.write64 (addr (s.machine.sp - 112) 64) (s.machine.readReg64 (.gpr 25))).write64
          (addr (s.machine.sp - 112) 72) (s.machine.readReg64 (.gpr 26)) :=
      slot q5 25 26 64 fr5 r5 (by decide) (by decide)
    have r6 : q6.regs = q2.regs :=
      (stageRegs q5 25 26 64).trans r5
    have m7 : q7.mem =
        (q6.mem.write64 (addr (s.machine.sp - 112) 80) (s.machine.readReg64 (.gpr 27))).write64
          (addr (s.machine.sp - 112) 88) (s.machine.readReg64 (.gpr 28)) :=
      slot q6 27 28 80 fr6 r6 (by decide) (by decide)
    rw [m7, m6, m5, m4, m3, m2]
    rfl
  · intro r h
    have allRegs : q7.regs = q2.regs :=
      (stageRegs q6 27 28 80).trans ((stageRegs q5 25 26 64).trans ((stageRegs q4 23 24 48).trans
        ((stageRegs q3 21 22 32).trans (stageRegs q2 19 20 16))))
    rw [allRegs]
    exact (framePointerOther q1 r h).trans (congrArg (fun rf => RegFile.read rf r) (initialRegs _))

end Quic.RecvPN.ARM64
