import Proofs.QuicDetectLossARM64Entry
import Proofs.QuicDetectLossARM64Epilogue
import Proofs.QuicDetectLossARM64SavedFrame

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private abbrev addr := instructionAddress

/-- The invalid-space status is set before entering the shared epilogue. -/
theorem invalid_status (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 143) :
    ∃ t, Fetched (program base) s [.fetch (addr base 143) 4] t ∧
      t.pc = addr base 144 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 0#5 = 2 := by
  let ins := Instr.moveWide .W64 .MOVZ (.gpr 0) 2 0
  let t := (set s 0 2).setPC (addr base 144)
  have effect : (program base).evalInst ins s = t := by
    simp [ins, t, Program.evalInst, execInstWithSvc, set, State.writeReg, State.writeReg64,
      State.setPC, State.advancePC, pc, addr, instructionAddress, BitVec.add_assoc]
  have run := stepAt base s t t ⟨143, by decide⟩ ins image running pc (by decide +kernel) effect (.done t)
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_⟩
  · simpa only [observe, ins, pc] using run
  · simp [t, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]

/-- The successful exit sets status zero and branches to the shared
epilogue without touching data memory. -/
theorem success_status (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 141) :
    ∃ t, Fetched (program base) s [.fetch (addr base 141) 4, .fetch (addr base 142) 4] t ∧
      t.pc = addr base 144 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      value t 0#5 = 0 ∧ ∀ r : BitVec 5, r ≠ 0#5 → value t r = value s r := by
  let status := Instr.moveWide .W64 .MOVZ (.gpr 0) 0 0
  let branch := Instr.b 8
  let a := (set s 0 0).setPC (addr base 142)
  let t := a.setPC (addr base 144)
  have first : (program base).evalInst status s = a := by
    simp [status, a, Program.evalInst, execInstWithSvc, set, State.writeReg, State.writeReg64,
      State.setPC, State.advancePC, pc, addr, instructionAddress, BitVec.add_assoc]
  have next : (program base).evalInst branch a = t := by
    simp [branch, a, t, Program.evalInst, execInstWithSvc, set, State.writeReg64,
      State.setPC, addr, instructionAddress, BitVec.add_assoc]
  have tail := stepAt base a t t ⟨142, by decide⟩ branch image running rfl
    (by decide +kernel) next (.done t)
  have run := stepAt base s a t ⟨141, by decide⟩ status image running pc
    (by decide +kernel) first tail
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, ?_⟩
  · simpa only [observe, status, branch, pc, show a.pc = addr base 142 from rfl] using run
  · simp [t, a, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  · intro r h
    simp [t, a, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h]

/-- Complete exact linked execution for invalid-space requests. The only
writes save the caller's registers in the private frame. The function reads
the two request words, restores its stack and saved registers, and returns 2. -/
theorem invalid_space_return (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 0) (aligned : s.spAligned = true)
    (frame : Separated base (4 * words.length) (stackBase s) 176)
    (writable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canWrite (stackBase s + BitVec.ofNat 64 offset) 8 = true)
    (readable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canRead (stackBase s + BitVec.ofNat 64 offset) 8 = true)
    (requestConn : s.mem.canRead (value s 1#5) 8 = true)
    (requestSpace : s.mem.canRead (value s 1#5 + 8) 8 = true)
    (requestApart : Separated (value s 1#5 + 8) 8 (stackBase s) 96)
    (invalid : 2 < (s.mem.read64 (value s 1#5 + 8)).toNat) :
    let sp := stackBase s
    ∃ t, Fetched (program base) s
      [.fetch (addr base 0) 4, .write sp 16, .fetch (addr base 1) 4,
        .fetch (addr base 2) 4, .write (sp + 16) 16,
        .fetch (addr base 3) 4, .write (sp + 32) 16,
        .fetch (addr base 4) 4, .write (sp + 48) 16,
        .fetch (addr base 5) 4, .write (sp + 64) 16,
        .fetch (addr base 6) 4, .write (sp + 80) 16,
        .fetch (addr base 7) 4, .fetch (addr base 8) 4, .read (value s 1#5) 8,
        .fetch (addr base 9) 4, .fetch (addr base 10) 4, .read (value s 1#5 + 8) 8,
        .fetch (addr base 11) 4, .fetch (addr base 12) 4,
        .fetch (addr base 143) 4, .fetch (addr base 144) 4, .read (sp + 80) 16,
        .fetch (addr base 145) 4, .read (sp + 64) 16,
        .fetch (addr base 146) 4, .read (sp + 48) 16,
        .fetch (addr base 147) 4, .read (sp + 32) 16,
        .fetch (addr base 148) 4, .read (sp + 16) 16,
        .fetch (addr base 149) 4, .read sp 16, .fetch (addr base 150) 4] t ∧
      t.pc = value s 30#5 ∧ t.sp = s.sp ∧ t.mem = saveRegisters s ∧
      t.status = .Running ∧ value t 0#5 = 2 ∧ value t 29#5 = value s 29#5 ∧
      value t 30#5 = value s 30#5 ∧
      ∀ reg : BitVec 5, 19 ≤ reg.toNat → reg.toNat ≤ 28 → value t reg = value s reg := by
  obtain ⟨a, prologue, aPC, aSP, aMem, aLive, aAligned, aImage, _, aRegs⟩ :=
    detector_prologue base s image running pc aligned frame writable
  have aReq : value a 1#5 = value s 1#5 := aRegs 1#5 (by decide)
  have aConn : a.mem.canRead (value a 1#5) 8 = true := by
    rw [aReq, aMem]
    exact saved_registers_readable s _ 8 requestConn
  have aSpace : a.mem.canRead (value a 1#5 + 8) 8 = true := by
    rw [aReq, aMem]
    exact saved_registers_readable s _ 8 requestSpace
  obtain ⟨b, request, bPC, bMem, bSP, bLive, _, _, _, _⟩ :=
    request_gate base a aImage aLive aPC aConn aSpace
  rw [aReq] at request bPC
  rw [aMem, saved_registers_outside s _ requestApart, if_pos invalid] at bPC
  have bImage : HasImage base b.mem := by rw [bMem]; exact aImage
  obtain ⟨c, status, cPC, cMem, cSP, cLive, code⟩ :=
    invalid_status base b bImage bLive bPC
  have cImage : HasImage base c.mem := by rw [cMem]; exact bImage
  have cAligned : c.spAligned = true := by simpa only [State.spAligned, cSP, bSP] using aAligned
  have restoredReadable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      c.mem.canRead (c.sp + BitVec.ofNat 64 offset) 8 = true := by
    intro offset ord fit
    rw [cMem, bMem, aMem, cSP, bSP, aSP]
    exact saved_registers_readable s _ 8 (readable offset ord fit)
  obtain ⟨t, finish, ret, stack, mem, live, fp, lr, saved, stable⟩ :=
    detector_epilogue base c cImage cLive cPC cAligned restoredReadable
  rw [cSP, bSP, aSP] at finish ret stack fp lr saved
  rw [cMem, bMem, aMem] at ret mem fp lr saved
  have result : value t 0#5 = 2 := (stable 0#5 (by decide)).trans code
  have fpWord : (saveRegisters s).read64 (stackBase s) = value s 29#5 := by
    have confirmed := saved_register_word s ⟨0, by decide⟩
    have word : (saveRegisters s).read64 (stackBase s + 0#64) = value s 29#5 := confirmed
    rw [BitVec.add_zero] at word
    exact word
  have lrWord : (saveRegisters s).read64 (stackBase s + 8) = value s 30#5 :=
    saved_register_word s ⟨1, by decide⟩
  refine ⟨t, ?_, ret.trans lrWord, ?_, mem, live, result, fp.trans fpWord, lr.trans lrWord, ?_⟩
  · have entryRun := fetchedAppend base s a b _ _ prologue request
    have suffix := fetchedAppend base b c t _ _ status finish
    exact fetchedAppend base s b t _ _ entryRun suffix
  · rw [stack, stackBase, BitVec.sub_add_cancel]
  · intro reg lo hi
    exact (saved reg lo hi).trans (saved_frame_word s reg lo hi)

end Quic.DetectLoss.ARM64
