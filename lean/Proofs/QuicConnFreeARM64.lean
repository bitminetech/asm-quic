import Expected.QuicConnFree

namespace Quic.ConnFree.ARM64

open Arm64

set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

/-- Common Linux, macOS and Windows linked image, offsets 48 through 87. -/
def linkedWords : List (BitVec 32) :=
  [0xf9444a76, 0xb4000136, 0xf9444e69, 0x8b16036a, 0x8b091d4a,
   0xf9400140, 0xb4000040, 0x97ffdde9, 0xaa1603e0, 0x97ffdde7]

def linkedInstructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 0x890),
   .cbz .W64 false (.gpr 22) 36,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 0x898),
   .addSubShift .W64 .ADD (.gpr 10) (.gpr 27) (.gpr 22) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 7,
   .ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 10) 0),
   .cbz .W64 false (.gpr 0) 8,
   .bl (-34908),
   .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0,
   .bl (-34916)]

theorem linked_decode : linkedWords.map decode = linkedInstructions.map some := by
  decide

def linkedSites (entry : Word) : Sites :=
  { entry, token := entry + 40, heap := entry - 34880,
    afterHistory := entry + 32, afterRing := entry + 40 }

def linkedProgram (entry : Word) : Program := Program.ofWords entry linkedWords

def Encoded (entry : Word) (mem : Memory) (index : Fin linkedWords.length) : Prop :=
  let pc := entry + BitVec.ofNat 64 (4 * index.val)
  pc.toNat % 4 = 0 ∧ mem.canExec pc 4 = true ∧ mem.read32 pc = linkedWords[index.val]

private theorem fetchOne {entry : Word} {mem : Memory} (i : Fin linkedWords.length)
    (image : Encoded entry mem i) :
    (linkedProgram entry).fetchMem mem (entry + BitVec.ofNat 64 (4 * i.val)) =
      some (linkedInstructions[i.val]'(by exact i.isLt)) := by
  have decoded := congrArg (fun list : List (Option Instr) => list[i.val]?) linked_decode
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < linkedInstructions.length from i.isLt),
    Option.map_some, Option.some.injEq] at decoded
  obtain ⟨aligned, executable, word⟩ := image
  unfold linkedProgram Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decoded, ne_self_iff_false]
  rfl

private theorem stepOne {entry : Word} {s t : State} (i : Fin linkedWords.length)
    (pc : s.pc = entry + BitVec.ofNat 64 (4 * i.val))
    (running : s.status = .Running) (image : Encoded entry s.mem i)
    (effect : (linkedProgram entry).evalInst (linkedInstructions[i.val]'(by exact i.isLt)) s = t) :
    Step (linkedProgram entry) s t := by
  rw [← effect]
  exact .exec running (pc.symm ▸ fetchOne i image)

theorem release_ring_dispatch {entry : Word} {s : State} {savedRing : Word}
    (pc : s.pc = entry + 32) (running : s.status = .Running)
    (ringReg : s.readReg64 (.gpr 22) = savedRing)
    (first : Encoded entry s.mem ⟨8, by decide⟩)
    (second : Encoded entry s.mem ⟨9, by decide⟩) :
    RingDispatch (linkedProgram entry) (linkedSites entry) s savedRing := by
  let u := (s.writeReg64 (.gpr 0) savedRing).setPC (entry + 36)
  let t := (u.writeReg64 (.gpr 30) (entry + 40)).setPC (entry - 34880)
  have h8 : (linkedProgram entry).evalInst linkedInstructions[8] s = u := by
    simp [linkedProgram, linkedInstructions, u, pc, Program.evalInst,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, BitVec.add_assoc] at ringReg ⊢
    rw [ringReg]
  have h9 : (linkedProgram entry).evalInst linkedInstructions[9] u = t := by
    simp [linkedProgram, linkedInstructions, u, t, Program.evalInst, execInstWithSvc,
      Reg.lr, State.setPC, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  refine ⟨2, t, by decide, .next (stepOne ⟨8, by decide⟩ pc running first h8)
    (.next (stepOne ⟨9, by decide⟩ rfl running second h9) (.done t)), ?_⟩
  simp [HeapEntry, linkedSites, t, u, State.readReg64, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write, running]

private theorem addCarryClear (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem scaleRecord (v : Word) : v <<< (7 : Nat) = recordSize * v := by
  apply BitVec.eq_of_toNat_eq
  simp [recordSize, BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, Nat.mul_comm]

theorem first_dispatch {entry : Word} {s : State}
    (pc : s.pc = entry) (running : s.status = .Running)
    (image : ∀ i, Encoded entry s.mem i) (readable : Readable s) :
    FirstDispatch (linkedProgram entry) (linkedSites entry) s := by
  let program := linkedProgram entry
  let r := ring s
  let a := stateBase s + r
  let c := capacity s
  let d := historyAddress s
  let h := history s
  let s1 := (s.writeReg64 (.gpr 22) r).setPC (entry + 4)
  have h0 : program.evalInst linkedInstructions[0] s = s1 := by
    have rd := readable.1
    change s.mem.canRead (s.regs.regs 19#5 + 2192#64) 8 = true at rd
    simp [program, linkedProgram, linkedInstructions, s1, r, ring, sentOffset, connection, pc,
      Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, rd]
  have at1 : Step program s s1 :=
    stepOne ⟨0, by decide⟩ (by simpa using pc) running (image ⟨0, by decide⟩) h0
  unfold FirstDispatch
  by_cases empty : ring s = 0
  · rw [if_pos empty]
    let t := s1.setPC (entry + 40)
    have h1 : program.evalInst linkedInstructions[1] s1 = t := by
      simp [program, linkedProgram, linkedInstructions, s1, t, r, empty,
        Program.evalInst, execInstWithSvc, State.readReg, State.readReg64,
        State.writeReg64, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]
    exact ⟨2, t, by decide, .next at1 (.next
      (stepOne ⟨1, by decide⟩ rfl running (image ⟨1, by decide⟩) h1) (.done t)),
      rfl, running, rfl⟩
  rw [if_neg empty]
  let s2 := s1.setPC (entry + 8)
  let s3 := (s2.writeReg64 (.gpr 9) c).setPC (entry + 12)
  let s4 := (s3.writeReg64 (.gpr 10) a).setPC (entry + 16)
  let s5 := (s4.writeReg64 (.gpr 10) d).setPC (entry + 20)
  let s6 := (s5.writeReg64 (.gpr 0) h).setPC (entry + 24)
  have h1 : program.evalInst linkedInstructions[1] s1 = s2 := by
    simp [program, linkedProgram, linkedInstructions, s1, s2, r, empty,
      Program.evalInst, execInstWithSvc, State.readReg, State.readReg64,
      State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      BitVec.add_assoc]
    exact empty
  have h2 : program.evalInst linkedInstructions[2] s2 = s3 := by
    have rd := (readable.2 empty).1
    change s.mem.canRead (s.regs.regs 19#5 + 2200#64) 8 = true at rd
    simp [program, linkedProgram, linkedInstructions, s1, s2, s3, c, capacity,
      sentCapacity, connection, Program.evalInst, execInstWithSvc, execLdr,
      evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      MemWidth.bytes, Memory.readSized, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, rd, BitVec.add_assoc]
  have h3 : program.evalInst linkedInstructions[3] s3 = s4 := by
    simp [program, linkedProgram, linkedInstructions, s1, s2, s3, s4, a, stateBase,
      Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      addCarryClear, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]
  have h4 : program.evalInst linkedInstructions[4] s4 = s5 := by
    simp [program, linkedProgram, linkedInstructions, s4, s5, s3, d, a, c,
      historyAddress, historyOffset, trailer, r, Program.evalInst, execInstWithSvc,
      execAddSubShift, evalAddSub, shiftVal, shift64, addCarryClear, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, BitVec.add_assoc, scaleRecord]
  have h5 : program.evalInst linkedInstructions[5] s5 = s6 := by
    have rd := (readable.2 empty).2
    change s.mem.canRead d 8 = true at rd
    simp [program, linkedProgram, linkedInstructions, s5, s6, s4, s3, s2, s1, h, history,
      Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
      State.readReg64, State.writeReg, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, rd, BitVec.add_assoc]
    rfl
  have throughLoads {n : Nat} {t : State} (tail : Segment program n s6 t) :
      Segment program (n + 6) s t :=
    .next at1 (.next (stepOne ⟨1, by decide⟩ rfl running (image ⟨1, by decide⟩) h1)
      (.next (stepOne ⟨2, by decide⟩ rfl running (image ⟨2, by decide⟩) h2)
        (.next (stepOne ⟨3, by decide⟩ rfl running (image ⟨3, by decide⟩) h3)
          (.next (stepOne ⟨4, by decide⟩ rfl running (image ⟨4, by decide⟩) h4)
            (.next (stepOne ⟨5, by decide⟩ rfl running (image ⟨5, by decide⟩) h5) tail)))))
  by_cases absent : history s = 0
  · rw [if_pos absent]
    let s8 := s6.setPC (entry + 32)
    have h6 : program.evalInst linkedInstructions[6] s6 = s8 := by
      simp [program, linkedProgram, linkedInstructions, s6, s8, h, absent,
        Program.evalInst, execInstWithSvc, State.readReg, State.readReg64,
        State.writeReg64, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]
    have rr : s8.readReg64 (.gpr 22) = r := by
      simp [s8, s6, s5, s4, s3, s2, s1, State.readReg64, State.writeReg64,
        State.setPC, RegFile.read, RegFile.write]
    obtain ⟨n, t, _, tail, effect⟩ :=
      release_ring_dispatch (entry := entry) (s := s8) rfl running rr
        (image ⟨8, by decide⟩) (image ⟨9, by decide⟩)
    exact ⟨n + 7, t, by omega, throughLoads (.next
      (stepOne ⟨6, by decide⟩ rfl running (image ⟨6, by decide⟩) h6) tail), effect⟩
  rw [if_neg absent]
  let s7 := s6.setPC (entry + 28)
  let t := (s7.writeReg64 (.gpr 30) (entry + 32)).setPC (entry - 34880)
  have h6 : program.evalInst linkedInstructions[6] s6 = s7 := by
    simp [program, linkedProgram, linkedInstructions, s6, s7, h, absent,
      Program.evalInst, execInstWithSvc, State.readReg, State.readReg64,
      State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      BitVec.add_assoc]
    exact absent
  have h7 : program.evalInst linkedInstructions[7] s7 = t := by
    simp [program, linkedProgram, linkedInstructions, s7, t, Program.evalInst,
      execInstWithSvc, Reg.lr, State.setPC, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  refine ⟨8, t, by decide, throughLoads (.next
    (stepOne ⟨6, by decide⟩ rfl running (image ⟨6, by decide⟩) h6)
    (.next (stepOne ⟨7, by decide⟩ rfl running (image ⟨7, by decide⟩) h7) (.done t))), ?_⟩
  simp [HeapEntry, linkedSites, t, s7, s6, s5, s4, s3, s2, s1,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write, running, r, h]

#print axioms linked_decode
#print axioms first_dispatch
#print axioms release_ring_dispatch

end Quic.ConnFree.ARM64
