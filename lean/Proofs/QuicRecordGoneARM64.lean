import Expected.QuicRecordGoneARM64

namespace Quic.RecordGone.ARM64

theorem image_decodes : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

open Arm64

private theorem fetch_at (base : BitVec 64) (m : Memory) (loaded : HasImage base m)
    (i : Fin words.length) :
    (program base).fetchMem m (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨align, execute, contents⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decodes
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  simp only [program, Program.fetchMem, align, execute, contents, decodes, Bool.not_true]
  rfl

theorem clear_and_store : ClearExpected := by
  intro base s image running pc
  dsimp only
  intro record writable
  let value := s.readReg64 (.gpr 22) &&& 0xfffffffffeffffff
  let middle := (s.writeReg64 (.gpr 9) value).advancePC
  let address := s.readReg64 (.gpr 20) + 16
  let last := (middle.setMem (s.mem.write64 address value)).advancePC
  refine ⟨.logicalImm .W64 .AND (.gpr 9) (.gpr 22) 0xfffffffffeffffff,
    .str .X64 (.gpr 9) (.Offset (.gpr 20) 16), middle, last, ?_, ?_, running, ?_, ?_, running, ?_, rfl⟩
  · rw [pc]
    exact fetch_at base s.mem image ⟨13, by decide⟩
  · simp [Program.evalInst, execInstWithSvc, execLogicalImm,
      evalLogical, middle, value, State.readReg, State.readReg64, State.writeReg, State.writeReg64]
  · have next : middle.pc = base + 56 := by
      simp [middle, State.advancePC, State.writeReg64,
        pc, BitVec.add_assoc]
    rw [next]
    exact fetch_at base s.mem image ⟨14, by decide⟩
  · have unchanged : middle.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := by
      simp [middle, State.advancePC, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write]
    have result : middle.readReg64 (.gpr 9) = value := by
      simp [middle, State.advancePC, State.writeReg64,
        State.readReg64, RegFile.read, RegFile.write]
    have allowed : middle.mem.canWrite (middle.readReg64 (.gpr 20) + 16) 8 = true := by
      rw [unchanged]
      exact writable
    change (program base).evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 20) 16)) middle = last
    simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, Memory.writeSized]
    change (if middle.mem.canWrite (middle.readReg64 (.gpr 20) + 16) 8 = false then _
      else (middle.setMem (middle.mem.write64 (middle.readReg64 (.gpr 20) + 16)
        (middle.readReg64 (.gpr 9)))).advancePC) = last
    rw [allowed]
    simp only [Bool.true_eq_false, if_false]
    rw [unchanged, result]
    rfl
  · simp [last, middle, State.advancePC, State.writeReg64, State.setMem,
      pc, BitVec.add_assoc]

end Quic.RecordGone.ARM64
