import Models.QuicV2ARM64
import Proofs.QuicVgetARM64

namespace Quic.V2.ARM64
open Arm64

set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false

private def setupInst : List Instr :=
  [.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0,
   .ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0),
   .addSubShift .W64 .ADD (.gpr 20) (.gpr 19) (.gpr 20) .LSL 0,
   .logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 2) .sp 112 false,
   .bl (-57056)]

theorem first_call_decodes :
    ((words.drop 7).take 6).map decode = setupInst.map some := by decide +kernel

private theorem fetchedAt {base : Word} {s q t : State} {event : Quic.Vget.TraceEvent}
    {tail : List Quic.Vget.TraceEvent} (entry : FirstCallEntry base s)
    (i : Fin setupInst.length) (image : q.mem = s.mem)
    (run : q.status = .Running) (position : q.pc = base + BitVec.ofNat 64 (28 + 4 * i.val))
    (observation : Quic.Vget.ARM64.observeStep q setupInst[i.val] = event)
    (rest : Quic.Vget.ARM64.Fetched (program base)
      ((program base).evalInst setupInst[i.val] q) tail t) :
    Quic.Vget.ARM64.Fetched (program base) q (event :: tail) t := by
  rw [← observation]
  apply Quic.Vget.ARM64.Fetched.next run ?_ rest
  obtain ⟨alignment, permission, stored⟩ := entry.image ⟨7 + i.val, by have := i.isLt; change i.val < 6 at this; change 7 + i.val < 57; omega⟩
  have bytesAt : decode (words[7 + i.val]'(by have := i.isLt; change i.val < 6 at this; change 7 + i.val < 57; omega)) =
      some setupInst[i.val] := by
    have extracted := congrArg (fun list : List (Option Instr) => list[i.val]?) first_call_decodes
    simp only [List.getElem?_map, List.getElem?_take, List.getElem?_drop] at extracted
    have h : i.val < 6 := i.isLt
    rw [if_pos h, List.getElem?_eq_getElem (show 7 + i.val < words.length from by change 7 + i.val < 57; omega),
      List.getElem?_eq_getElem i.isLt] at extracted
    exact Option.some.inj extracted
  rw [image, position, show 28 + 4 * i.val = 4 * (7 + i.val) by omega]
  simp only [program, Program.fetchMem, alignment, permission, stored, bytesAt, Bool.not_true]
  rfl

private theorem addCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

theorem first_call_fetched : FirstCallExpected := by
  intro base s e
  let read (r : BitVec 5) := s.readReg64 (.gpr r)
  let count := s.mem.read64 (read 1)
  let s1 := (s.writeReg64 (.gpr 19) (read 0)).advancePC
  let s2 := (s1.writeReg64 (.gpr 20) count).advancePC
  let s3 := (s2.writeReg64 (.gpr 20) (read 0 + count)).advancePC
  let s4 := (s3.writeReg64 (.gpr 21) (read 2)).advancePC
  let s5 := (s4.writeReg64 (.gpr 2) (s.sp + 112)).advancePC
  let done := (s5.writeReg64 .lr (base + 52)).setPC (base - 57008)
  have h1 : (program base).evalInst setupInst[0] s = s1 := by
    simp [setupInst, program, s1, read, Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64]
  have h2 : (program base).evalInst setupInst[1] s1 = s2 := by
    have allowed : s1.mem.canRead (s1.readReg64 (.gpr 1) + 0) 8 = true := by
      simpa [s1, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
        using e.countReadable
    rw [show setupInst[1] = .ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 0) by rfl]
    calc
      _ = (s1.writeReg64 (.gpr 20) (s1.mem.read64 (s1.readReg64 (.gpr 1) + 0))).advancePC :=
        Quic.Vget.ARM64.wordLoad base s1 20 1 0 allowed
      _ = s2 := by
        simp [s1, s2, count, read, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have h3 : (program base).evalInst setupInst[2] s2 = s3 := by
    simp [setupInst, program, s1, s2, s3, count, read, Program.evalInst, execInstWithSvc,
      evalAddSub, addCarry, shiftVal, shift64, evalLogical, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write]
  have h4 : (program base).evalInst setupInst[3] s3 = s4 := by
    simp [setupInst, program, s1, s2, s3, s4, read, Program.evalInst, execInstWithSvc, shiftVal, shift64, evalLogical,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have h5 : (program base).evalInst setupInst[4] s4 = s5 := by
    simp [setupInst, program, s1, s2, s3, s4, s5, Program.evalInst, execInstWithSvc, execAddSubImm,
      evalAddSub, addCarry, shiftVal, shift64, evalLogical, State.readReg64, State.readReg, State.writeReg, State.writeReg64,
      State.advancePC]
  have h6 : (program base).evalInst setupInst[5] s5 = done := by
    simp [setupInst, program, s1, s2, s3, s4, s5, done, Program.evalInst, execInstWithSvc,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      e.pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  refine ⟨done, rfl, ?_, ?_⟩
  · change Quic.Vget.ARM64.Fetched (program base) s
      [(base + 28, none, none), (base + 32, some (read 1, 8), none),
       (base + 36, none, none), (base + 40, none, none),
       (base + 44, none, none), (base + 48, none, none)] done
    refine fetchedAt e ⟨0, by decide⟩ rfl e.running ?_ ?_ ?_
    · simp [State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc, Quic.Vget.ARM64.observeStep, setupInst, evalAddrMode,
        State.readReg64, RegFile.read, RegFile.write, read]
    rw [h1]
    refine fetchedAt e ⟨1, by decide⟩ rfl e.running ?_ ?_ ?_
    · simp [s1, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [s1, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc, Quic.Vget.ARM64.observeStep, setupInst, evalAddrMode,
        State.readReg64, RegFile.read, RegFile.write, read]
    rw [h2]
    refine fetchedAt e ⟨2, by decide⟩ rfl e.running ?_ ?_ ?_
    · simp [s1, s2, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [s1, s2, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc, Quic.Vget.ARM64.observeStep, setupInst, evalAddrMode,
        State.readReg64, RegFile.read, RegFile.write, read]
    rw [h3]
    refine fetchedAt e ⟨3, by decide⟩ rfl e.running ?_ ?_ ?_
    · simp [s1, s2, s3, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [s1, s2, s3, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc, Quic.Vget.ARM64.observeStep, setupInst, evalAddrMode,
        State.readReg64, RegFile.read, RegFile.write, read]
    rw [h4]
    refine fetchedAt e ⟨4, by decide⟩ rfl e.running ?_ ?_ ?_
    · simp [s1, s2, s3, s4, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [s1, s2, s3, s4, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc, Quic.Vget.ARM64.observeStep, setupInst, evalAddrMode,
        State.readReg64, RegFile.read, RegFile.write, read]
    rw [h5]
    refine fetchedAt e ⟨5, by decide⟩ rfl e.running ?_ ?_ ?_
    · simp [s1, s2, s3, s4, s5, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc]
    · simp [s1, s2, s3, s4, s5, State.advancePC, State.writeReg64, e.pc, BitVec.add_assoc, Quic.Vget.ARM64.observeStep, setupInst, evalAddrMode,
        State.readReg64, RegFile.read, RegFile.write, read]
    rw [h6]
    exact .done done
  · simp [done, s1, s2, s3, s4, s5, count, read, State.setPC, State.readReg64, State.writeReg64,
      State.advancePC, RegFile.read, RegFile.write, e.running]

#print axioms first_call_fetched

end Quic.V2.ARM64
