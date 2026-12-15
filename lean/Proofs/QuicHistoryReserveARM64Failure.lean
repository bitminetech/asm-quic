import Proofs.QuicHistoryReserveARM64Scan

namespace Quic.HistoryReserve.ARM64

open Arm64
set_option maxHeartbeats 3000000


private abbrev W := BitVec 64

private def pairs : List (Reg × Reg × W) :=
  [(.gpr 27, .gpr 28, 80), (.gpr 25, .gpr 26, 64), (.gpr 23, .gpr 24, 48),
    (.gpr 21, .gpr 22, 32), (.gpr 19, .gpr 20, 16)]

private def loadPair (r : Reg × Reg × W) : Instr := .ldp .W64 false r.1 r.2.1 (.Offset .sp r.2.2)

private def lastPair : Instr := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 128)

def failureInstructions : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 0) 1 0] ++ pairs.map loadPair ++ [lastPair, .ret .lr]

theorem failure_decodes :
    (words.drop 95).map decode = failureInstructions.map some := by
  decide +kernel

private theorem offsetLoad (base : W) (s : State) (a b : Reg) (off : W)
    (aligned : s.spAligned = true) (first : s.mem.canRead (s.sp + off) 8 = true)
    (second : s.mem.canRead (s.sp + off + 8) 8 = true) :
    (program base).evalInst (loadPair (a,b,off)) s =
      ((s.writeReg64 a (s.mem.read64 (s.sp + off))).writeReg64 b
        (s.mem.read64 (s.sp + off + 8))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [first, second]
  rfl

private theorem lastLoad (base : W) (s : State)
    (aligned : s.spAligned = true) (first : s.mem.canRead s.sp 8 = true)
    (second : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst lastPair s =
      (((s.writeReg64 .sp (s.sp + 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [first, second]
  rfl

theorem alloc_failure_gate (base : W) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 248) (failed : s.readReg64 (.gpr 0) = 0) :
    Step (program base) s (s.setPC (base + 380)) := by
  let gate := Instr.cbz .W64 false (.gpr 0) 132
  have exactWord : decode words[62]! = some gate := by decide +kernel
  have exec : (program base).evalInst gate s = s.setPC (base + 380) := by
    change (if s.readReg64 (.gpr 0) == 0 then s.setPC (s.pc + 132) else s.advancePC) = _
    simp only [failed, beq_self_eq_true, if_true, pc, BitVec.add_assoc]
    rfl
  rw [← exec]
  apply Step.exec running
  rw [pc]
  let i : Fin words.length := ⟨62, by decide +kernel⟩
  change (program base).fetchMem s.mem (base + BitVec.ofNat 64 (4 * i.val)) = some gate
  rw [fetch_instruction image i]
  exact exactWord

/-- The common fetched epilogue reloads the frame and returns to its saved
continuation, preserving memory and the preselected result code. -/
theorem fetched_return (base : W) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 384)
    (aligned : s.spAligned = true)
    (readFrame : ∀ i : Nat, i < 12 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true) :
    ∃ after, ScanSteps (program base) s after ∧ after.mem = s.mem ∧
      after.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
      after.pc = s.mem.read64 (s.sp + 8) ∧ after.sp = s.sp + 128 ∧
      after.readReg64 (.gpr 27) = s.mem.read64 (s.sp + 80) := by
  let p0 := s
  let p1 := ((p0.writeReg64 (.gpr 27) (s.mem.read64 (s.sp + 80#64))).writeReg64
    (.gpr 28) (s.mem.read64 (s.sp + 88#64))).advancePC
  let p2 := ((p1.writeReg64 (.gpr 25) (s.mem.read64 (s.sp + 64#64))).writeReg64
    (.gpr 26) (s.mem.read64 (s.sp + 72#64))).advancePC
  let p3 := ((p2.writeReg64 (.gpr 23) (s.mem.read64 (s.sp + 48#64))).writeReg64
    (.gpr 24) (s.mem.read64 (s.sp + 56#64))).advancePC
  let p4 := ((p3.writeReg64 (.gpr 21) (s.mem.read64 (s.sp + 32#64))).writeReg64
    (.gpr 22) (s.mem.read64 (s.sp + 40#64))).advancePC
  let p5 := ((p4.writeReg64 (.gpr 19) (s.mem.read64 (s.sp + 16#64))).writeReg64
    (.gpr 20) (s.mem.read64 (s.sp + 24#64))).advancePC
  let p6 := (((p5.writeReg64 .sp (s.sp + 128)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64
    .lr (s.mem.read64 (s.sp + 8))).advancePC
  have effect1 : (program base).evalInst (loadPair (.gpr 27, .gpr 28, 80)) p0 = p1 := by
    have word0 : p0.mem.canRead (p0.sp + 80) 8 = true := readFrame 10 (by decide)
    have word1 : p0.mem.canRead (p0.sp + 80 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readFrame 11 (by decide)
    rw [offsetLoad base p0 (.gpr 27) (.gpr 28) 80 aligned word0 word1]
    change ((p0.writeReg64 (.gpr 27) (s.mem.read64 (s.sp + 80#64))).writeReg64
      (.gpr 28) (s.mem.read64 (s.sp + 80#64 + 8#64))).advancePC = p1
    rw [BitVec.add_assoc]
    rfl
  have effect2 : (program base).evalInst (loadPair (.gpr 25, .gpr 26, 64)) p1 = p2 := by
    have word0 : p1.mem.canRead (p1.sp + 64) 8 = true := readFrame 8 (by decide)
    have word1 : p1.mem.canRead (p1.sp + 64 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 64#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readFrame 9 (by decide)
    rw [offsetLoad base p1 (.gpr 25) (.gpr 26) 64 aligned word0 word1]
    change ((p1.writeReg64 (.gpr 25) (s.mem.read64 (s.sp + 64#64))).writeReg64
      (.gpr 26) (s.mem.read64 (s.sp + 64#64 + 8#64))).advancePC = p2
    rw [BitVec.add_assoc]
    rfl
  have effect3 : (program base).evalInst (loadPair (.gpr 23, .gpr 24, 48)) p2 = p3 := by
    have word0 : p2.mem.canRead (p2.sp + 48) 8 = true := readFrame 6 (by decide)
    have word1 : p2.mem.canRead (p2.sp + 48 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 48#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readFrame 7 (by decide)
    rw [offsetLoad base p2 (.gpr 23) (.gpr 24) 48 aligned word0 word1]
    change ((p2.writeReg64 (.gpr 23) (s.mem.read64 (s.sp + 48#64))).writeReg64
      (.gpr 24) (s.mem.read64 (s.sp + 48#64 + 8#64))).advancePC = p3
    rw [BitVec.add_assoc]
    rfl
  have effect4 : (program base).evalInst (loadPair (.gpr 21, .gpr 22, 32)) p3 = p4 := by
    have word0 : p3.mem.canRead (p3.sp + 32) 8 = true := readFrame 4 (by decide)
    have word1 : p3.mem.canRead (p3.sp + 32 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 32#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readFrame 5 (by decide)
    rw [offsetLoad base p3 (.gpr 21) (.gpr 22) 32 aligned word0 word1]
    change ((p3.writeReg64 (.gpr 21) (s.mem.read64 (s.sp + 32#64))).writeReg64
      (.gpr 22) (s.mem.read64 (s.sp + 32#64 + 8#64))).advancePC = p4
    rw [BitVec.add_assoc]
    rfl
  have effect5 : (program base).evalInst (loadPair (.gpr 19, .gpr 20, 16)) p4 = p5 := by
    have word0 : p4.mem.canRead (p4.sp + 16) 8 = true := readFrame 2 (by decide)
    have word1 : p4.mem.canRead (p4.sp + 16 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true
      rw [BitVec.add_assoc]
      exact readFrame 3 (by decide)
    rw [offsetLoad base p4 (.gpr 19) (.gpr 20) 16 aligned word0 word1]
    change ((p4.writeReg64 (.gpr 19) (s.mem.read64 (s.sp + 16#64))).writeReg64
      (.gpr 20) (s.mem.read64 (s.sp + 16#64 + 8#64))).advancePC = p5
    rw [BitVec.add_assoc]
    rfl
  have first : p5.mem.canRead p5.sp 8 = true := by
    change s.mem.canRead s.sp 8 = true
    simpa using readFrame 0 (by decide)
  have last : (program base).evalInst lastPair p5 = p6 :=
    lastLoad base p5 aligned first (readFrame 1 (by decide))
  have ret : (program base).evalInst (.ret .lr) p6 = p6.setPC (s.mem.read64 (s.sp + 8)) := by
    change p6.setPC (p6.readReg64 .lr) = _
    simp [p6, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have statePtr : (p6.setPC (s.mem.read64 (s.sp + 8))).readReg64 (.gpr 27) =
      s.mem.read64 (s.sp + 80) := by
    simp [p6, p5, p4, p3, p2, p1, p0, State.readReg64, State.writeReg64, State.advancePC,
      State.setPC, RegFile.read, RegFile.write]
  have status : (p6.setPC (s.mem.read64 (s.sp + 8))).readReg64 (.gpr 0) = s.readReg64 (.gpr 0) := by
    simp [p6, p5, p4, p3, p2, p1, p0, State.readReg64, State.writeReg64, State.advancePC,
      State.setPC, RegFile.read, RegFile.write]
  have fetched (state : State) (i : Fin words.length)
      (memory : state.mem = s.mem) (run : state.status = .Running)
      (atPC : state.pc = base + BitVec.ofNat 64 (4 * i.val)) (inst : Instr)
      (decoded : decode words[i.val] = some inst) :
      Step (program base) state ((program base).evalInst inst state) := by
    apply Step.exec run
    rw [atPC, memory, fetch_instruction image i, decoded]
  have q1 : p1.pc = base + 388 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have q2 : p2.pc = base + 392 := by
    change p1.pc + 4 = _
    rw [q1, BitVec.add_assoc]
    rfl
  have q3 : p3.pc = base + 396 := by
    change p2.pc + 4 = _
    rw [q2, BitVec.add_assoc]
    rfl
  have q4 : p4.pc = base + 400 := by
    change p3.pc + 4 = _
    rw [q3, BitVec.add_assoc]
    rfl
  have q5 : p5.pc = base + 404 := by
    change p4.pc + 4 = _
    rw [q4, BitVec.add_assoc]
    rfl
  have q6 : p6.pc = base + 408 := by
    change p5.pc + 4 = _
    rw [q5, BitVec.add_assoc]
    rfl
  have a := fetched s ⟨96, by decide +kernel⟩ rfl running pc _ (by decide +kernel :
    decode words[96]! = some (loadPair (.gpr 27, .gpr 28, 80)))
  have b := fetched p1 ⟨97, by decide +kernel⟩ rfl running q1 _ (by decide +kernel :
    decode words[97]! = some (loadPair (.gpr 25, .gpr 26, 64)))
  have c := fetched p2 ⟨98, by decide +kernel⟩ rfl running q2 _ (by decide +kernel :
    decode words[98]! = some (loadPair (.gpr 23, .gpr 24, 48)))
  have d := fetched p3 ⟨99, by decide +kernel⟩ rfl running q3 _ (by decide +kernel :
    decode words[99]! = some (loadPair (.gpr 21, .gpr 22, 32)))
  have e := fetched p4 ⟨100, by decide +kernel⟩ rfl running q4 _ (by decide +kernel :
    decode words[100]! = some (loadPair (.gpr 19, .gpr 20, 16)))
  have f := fetched p5 ⟨101, by decide +kernel⟩ rfl running q5 lastPair (by decide +kernel)
  have g := fetched p6 ⟨102, by decide +kernel⟩ rfl running q6 (.ret .lr) (by decide +kernel)
  rw [effect1] at a
  rw [effect2] at b
  rw [effect3] at c
  rw [effect4] at d
  rw [effect5] at e
  rw [last] at f
  rw [ret] at g
  exact ⟨p6.setPC (s.mem.read64 (s.sp + 8)),
    .next a (.next b (.next c (.next d (.next e (.next f (.next g (.done _))))))),
    rfl, status, rfl, rfl, statePtr⟩

/-- From the linked failure label, setting the result and reloading the
stack are both fetched from the exact image. -/
theorem failure_return (base : W) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 380)
    (aligned : s.spAligned = true)
    (readFrame : ∀ i : Nat, i < 12 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true) :
    ∃ after, ScanSteps (program base) s after ∧ after.mem = s.mem ∧
      after.readReg64 (.gpr 0) = 1 ∧ after.pc = s.mem.read64 (s.sp + 8) ∧
      after.sp = s.sp + 128 ∧ after.readReg64 (.gpr 27) = s.mem.read64 (s.sp + 80) := by
  let setStatus : Instr := .moveWide .W64 .MOVZ (.gpr 0) 1 0
  let mid := (s.writeReg64 (.gpr 0) 1).advancePC
  have edge : Step (program base) s mid := by
    change Step (program base) s ((program base).evalInst setStatus s)
    apply Step.exec running
    rw [pc]
    let i : Fin words.length := ⟨95, by decide +kernel⟩
    change (program base).fetchMem s.mem (base + BitVec.ofNat 64 (4 * i.val)) = some setStatus
    rw [fetch_instruction image i]
    decide +kernel
  have nextPC : mid.pc = base + 384 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  obtain ⟨out, steps, memory, result, returnTo, sp, x27⟩ :=
    fetched_return base mid image running nextPC aligned readFrame
  exact ⟨out, .next edge steps, memory, result, returnTo, sp, x27⟩

/-- The linked success label selects zero and branches to the common
epilogue. The branch bypasses the failure result instruction. -/
theorem success_return (base : W) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 372)
    (aligned : s.spAligned = true)
    (readFrame : ∀ i : Nat, i < 12 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true) :
    ∃ after, ScanSteps (program base) s after ∧ after.mem = s.mem ∧
      after.readReg64 (.gpr 0) = 0 ∧ after.pc = s.mem.read64 (s.sp + 8) ∧
      after.sp = s.sp + 128 ∧ after.readReg64 (.gpr 27) = s.mem.read64 (s.sp + 80) := by
  let setStatus : Instr := .moveWide .W64 .MOVZ (.gpr 0) 0 0
  let wrote := (s.writeReg64 (.gpr 0) 0).advancePC
  let mid := wrote.setPC (base + 384)
  have edge : Step (program base) s wrote := by
    change Step (program base) s ((program base).evalInst setStatus s)
    apply Step.exec running
    rw [pc]
    let i : Fin words.length := ⟨93, by decide +kernel⟩
    change (program base).fetchMem s.mem (base + BitVec.ofNat 64 (4 * i.val)) = some setStatus
    rw [fetch_instruction image i]
    decide +kernel
  have nextPC : wrote.pc = base + 376 := by
    change s.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have go : Step (program base) wrote ((program base).evalInst (.b 8) wrote) := by
    have run : wrote.status = .Running := running
    apply Step.exec run
    rw [nextPC]
    let i : Fin words.length := ⟨94, by decide +kernel⟩
    change (program base).fetchMem s.mem (base + BitVec.ofNat 64 (4 * i.val)) = some (.b 8)
    rw [fetch_instruction image i]
    decide +kernel
  change Step (program base) wrote (wrote.setPC (wrote.pc + 8)) at go
  rw [nextPC, BitVec.add_assoc] at go
  obtain ⟨out, steps, memory, result, returnTo, sp, x27⟩ :=
    fetched_return base mid image running rfl aligned readFrame
  exact ⟨out, .next edge (.next go steps), memory, result, returnTo, sp, x27⟩

end Quic.HistoryReserve.ARM64
