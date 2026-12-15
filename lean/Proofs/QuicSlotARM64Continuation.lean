import Expected.QuicSlotARM64Continuation
import Proofs.QuicSlotARM64Stages

namespace Quic.Slot.ARM64
open Arm64 Quic.Put24.Contract
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def bytes : List UInt8 :=
  [0xfd, 0x7b, 0xc2, 0xa8, 0xc0, 0x03, 0x5f, 0xd6]
private def restore : Instr := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 32)
private def returnOp : Instr := .ret .lr

private theorem savedBytes {p} {load : Load p} {site s}
    (profile : p = .linuxArm ∨ p = .windowsArm ∨ p = .macosArm) (entry : ContinueEntry load site s) :
    site.continuation = bytes := by
  rcases profile with rfl | rfl | rfl <;>
    have member := entry.member <;>
    simp only [Registered.incoming, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl <;> rfl

private theorem retire {p} {load : Load p} {site s u v t events inst}
    (entry : ContinueEntry load site s) (raw : site.continuation = bytes)
    (index : Nat) (bound : index < 2) (kept : u.mem = s.mem)
    (live : u.status = .Running) (pc : u.pc = load.actualCall + 4 + BitVec.ofNat 64 (4 * index))
    (decodes : Arm64.decode (continuationWords[index]?.getD 0) = some inst)
    (step : (continuationProgram (load.actualCall + 4)).evalInst inst u = v)
    (tail : Continued (continuationProgram (load.actualCall + 4)) v events t) :
    Continued (continuationProgram (load.actualCall + 4)) u (observeContinuation u inst :: events) t := by
  apply Continued.next live
  · have ⟨aligned, executable⟩ := entry.exec index bound
    rw [pc, kept]
    have b (j : Nat) (small : j < 4) :
        s.mem.read8 (load.actualCall + 4 + BitVec.ofNat 64 (4 * index) + BitVec.ofNat 64 j) =
          (bytes[4 * index + j]'(by change 4 * index + j < 8; omega)).toBitVec := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      let k := 4 * index + j
      have h : k < site.continuation.length := by rw [raw]; change k < 8; dsimp [k]; omega
      have observed := entry.loaded k (by dsimp [k]; omega) h
      have byte := congrArg (fun data : List UInt8 => (data[k]?.getD 0).toBitVec) raw
      have inside : k < bytes.length := by change k < 8; dsimp [k]; omega
      change (site.continuation[k]?.getD 0).toBitVec = (bytes[k]?.getD 0).toBitVec at byte
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem inside] at byte
      exact observed.trans byte
    have read :
        s.mem.read32 (load.actualCall + 4 + BitVec.ofNat 64 (4 * index)) =
          continuationWords[index]?.getD 0 := by
      simp only [Memory.read32, b 0 (by decide), b 1 (by decide), b 2 (by decide), b 3 (by decide)]
      have sites : index = 0 ∨ index = 1 := by omega
      rcases sites with rfl | rfl <;> simp [bytes, continuationWords] <;> decide +kernel
    simp only [continuationProgram, Program.fetchMem, aligned, executable, read, decodes, Bool.not_true]
    rfl
  · rw [step]
    exact tail

private def frame (s : State) :=
  let fp := s.writeReg64 (.gpr 29) (s.mem.read64 s.sp)
  let lr := fp.writeReg64 .lr (s.mem.read64 (s.sp + 8))
  (lr.writeReg64 .sp (s.sp + 32)).advancePC

private theorem doFrame (base : Word) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (continuationProgram base).evalInst restore s = frame s := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem executes_continuation : ContinueMachineExpected := by
  intro p load site s profile entry
  dsimp only
  let base := load.actualCall + 4
  have raw := savedBytes profile entry
  have pc : s.pc = base := entry.pc
  let t := (frame s).setPC (s.mem.read64 (s.sp + 8))
  let trace := [observeContinuation s restore, observeContinuation (frame s) returnOp]
  refine ⟨trace, t, ?_, ?_, rfl, rfl, entry.live, rfl, ?_, ?_, ?_, ?_⟩
  · refine retire entry raw 0 (by decide) rfl entry.live (by simpa using pc) (by decide +kernel)
      (doFrame base s entry.stackAligned entry.readers.1 entry.readers.2) ?_
    have pc4 : (frame s).pc = base + 4 := by
      simp [frame, State.setPC, State.advancePC, State.writeReg64, pc]
    have done : (continuationProgram base).evalInst returnOp (frame s) = t := by
      change (frame s).setPC ((frame s).readReg64 .lr) = _
      simp [frame, t, State.setPC, State.advancePC,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
    exact retire entry raw 1 (by decide) rfl entry.live pc4 (by decide +kernel) done (.done _)
  · simp [trace, observeContinuation, observe, restore, returnOp, pc,
      frame, State.advancePC, State.writeReg64, State.setPC, State.readReg64, base]
  all_goals simp [t, frame, State.setPC, State.advancePC,
    State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  intro r h29 h30
  simp [h29, h30]

end Quic.Slot.ARM64
