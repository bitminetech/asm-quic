import Proofs.QuicRecvPNARM64Scan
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

end Quic.RecvPN.ARM64
