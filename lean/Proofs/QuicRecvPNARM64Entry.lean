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
    (Fragment.done ((slice l .recv).evalInst firstSave s.machine))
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
    (fetchRecv ready site pc decoded) (Fragment.done ((slice l .recv).evalInst (offsetSave a b off) s))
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

theorem writeStackKeepsImage {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (code : Linked.Code) (base : Address)
    (member : (⟨base, code.bytes.length⟩ : Region) ∈ codeRegions l)
    {m : Memory} (image : HasImage base code m) {off : Nat}
    (bound : off + 8 ≤ privateStackSize os.profile) (value : Word) :
    HasImage base code (m.write64 (addr (localStack os.profile s.machine.sp).base off) value) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := image i
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, write64Permissions] using executable
  · let p := addr base (4 * i.val)
    let fp := (localStack os.profile s.machine.sp).base
    have same (k : Nat) (hk : k < 4) :
        (m.write64 (addr fp off) value).cells (addr p k) = m.cells (addr p k) := by
      apply write64StableCell
      intro j hj
      rw [adjacentAdd, adjacentAdd]
      have iLt : i.val < code.bytes.length / 4 := Nat.lt_of_lt_of_eq i.isLt (wordBytes code)
      exact stackByteApart loaded.geom member bound (show 4 * i.val + k < code.bytes.length by omega) j hj
    change (m.write64 (addr fp off) value).read32 p = (words code)[i]
    have c0 := same 0 (by decide)
    have c1 := same 1 (by decide)
    have c2 := same 2 (by decide)
    have c3 := same 3 (by decide)
    change (m.write64 (addr fp off) value).cells (p + 0#64) = m.cells (p + 0#64) at c0
    change (m.write64 (addr fp off) value).cells (p + 1#64) = m.cells (p + 1#64) at c1
    change (m.write64 (addr fp off) value).cells (p + 2#64) = m.cells (p + 2#64) at c2
    change (m.write64 (addr fp off) value).cells (p + 3#64) = m.cells (p + 3#64) at c3
    change m.read32 p = (words code)[i] at word
    simpa only [Memory.read32, Memory.read8, c0, c1, c2, c3] using word

end Quic.RecvPN.ARM64
