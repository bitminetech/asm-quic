import Proofs.QuicStreamRefRISCV64Memory

noncomputable section
namespace Quic.StreamRef.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def finishReg (c : Call) (s : RAMMachine) (dest : Register) (value : RegisterType dest)
    (next : Nat) : RAMMachine :=
  go (put (stage c s next) dest value) (sitePC c next)

def finishStore (c : Call) (s : RAMMachine) (p v : Word) (next : Nat) : RAMMachine :=
  go (patchWord (stage c s next) p v) (sitePC c next)

private theorem frameStage {c : Call} (e : Entry c) {s : RAMMachine} (next : Nat)
    (frame : ProtectedFrame e.footprint c.initial s) :
    ProtectedFrame e.footprint c.initial (stage c s next) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem frameReg {c : Call} (e : Entry c) {s : RAMMachine} (dest : Register)
    (value : RegisterType dest) (next : Nat) (scratch : ScratchRegister dest)
    (frame : ProtectedFrame e.footprint c.initial s) :
    ProtectedFrame e.footprint c.initial (finishReg c s dest value next) :=
  frame_trans (frameStage e next frame)
    (frame_trans (frame_put _ _ _ _ scratch) (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem frameStore {c : Call} (e : Entry c) {s : RAMMachine} (p v : Word) (next : Nat)
    (apart : ∀ i, i < 8 → ¬ e.footprint (p + BitVec.ofNat 64 i).toNat)
    (frame : ProtectedFrame e.footprint c.initial s) :
    ProtectedFrame e.footprint c.initial (finishStore c s p v next) :=
  frame_trans (frameStage e next frame)
    (frame_trans (frame_patchWord _ _ _ _ apart) (frame_put _ _ _ _ (by simp [ScratchRegister])))

def countRead (c : Call) : RAMMachine := finishReg c (c.initial) .x14 (used c) 2
def slotScaled (c : Call) : RAMMachine := finishReg c (countRead c) .x15 (used c <<< (4 : Nat)) 6
def slotOffsetAdded (c : Call) : RAMMachine := finishReg c (slotScaled c) .x15 (c.packet + (used c <<< 4)) 8
def slotReady (c : Call) : RAMMachine := finishReg c (slotOffsetAdded c) .x15 (targetSlot c) 12
def kindRead (c : Call) : RAMMachine := finishReg c (slotReady c) .x16 ((mappedBytes c.map c.kindPtr 1).zeroExtend 64) 16
def generationRead (c : Call) : RAMMachine := finishReg c (kindRead c) .x17 ((mappedBytes c.map c.generationPtr 2).zeroExtend 64) 20
def indexRead (c : Call) : RAMMachine := finishReg c (generationRead c) .x5 ((mappedBytes c.map c.slotPtr 4).zeroExtend 64) 24
def generationShifted (c : Call) : RAMMachine := finishReg c (indexRead c) .x17 ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16) 26
def generationMerged (c : Call) : RAMMachine := finishReg c (generationShifted c) .x16 ((mappedBytes c.map c.kindPtr 1).zeroExtend 64 ||| ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16)) 30
def slotShifted (c : Call) : RAMMachine := finishReg c (generationMerged c) .x5 ((mappedBytes c.map c.slotPtr 4).zeroExtend 64 <<< 32) 32
def headerReady (c : Call) : RAMMachine := finishReg c (slotShifted c) .x16 (lo c) 36
def lowStored (c : Call) : RAMMachine := finishStore c (headerReady c) c.lowPhysical (lo c) 40
def highStored (c : Call) : RAMMachine := finishStore c (lowStored c) c.highPhysical (hi c) 44
def countIncremented (c : Call) : RAMMachine := finishReg c (highStored c) .x14 (used c + 1) 46
def countStored (c : Call) : RAMMachine := finishStore c (countIncremented c) c.countPhysical (used c + 1) 48
def statusSet (c : Call) : RAMMachine := finishReg c (countStored c) .x10 (0) 50

def returned (c : Call) : RAMMachine :=
  go (put (stage c (statusSet c) 52) .nextPC c.target) c.target

private theorem initialFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial c.initial := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩


private theorem countReadFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (countRead c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (initialFrame e)

private theorem step_countRead {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (c.initial) = .ok true (countRead c) := by
  let q := stage c (c.initial) 2
  have pc : (c.initial).regs.get? .PC = some (sitePC c 0) := by simpa [sitePC] using e.pc
  refine retireAt e 0 2 (by decide) (by decide) (initialFrame e) pc (sitePC c 2)
    (u := put q .x14 (used c)) ?_ ?_
  · change (execute_LOAD 48 (r 13) (r 14) false 8).run q = _
    have rd13 : (rX_bits (r 13)).run q = .ok (c.packet) q := by
      have atReg : q.regs.get? .x13 = some (c.packet) := by
        simp [q, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    have memory := readMapped8 e (physical := c.countPhysical) (r 13) c.packet 48 rd13
      (by simpa using e.readCount) (frameStage e _ (initialFrame e)) (fun _ _ => rfl)
    exact executeLoad q _ _ _ 48 (used c) (by simpa [used] using memory) rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem slotScaledFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (slotScaled c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (countReadFrame e)

private theorem step_slotScaled {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (countRead c) = .ok true (slotScaled c) := by
  let q := stage c (countRead c) 6
  have pc : (countRead c).regs.get? .PC = some (sitePC c 2) := read_put _ _ _
  refine retireAt e 2 4 (by decide) (by decide) (countReadFrame e) pc (sitePC c 6)
    (u := put q .x15 (used c <<< (4 : Nat))) ?_ ?_
  · change (execute_SHIFTIOP 4 (r 14) (r 15) .SLLI).run q = _
    have rd14 : (rX_bits (r 14)).run q = .ok (used c) q := by
      have atReg : q.regs.get? .x14 = some (used c) := by
        simp [q, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ atReg]
    simp only [execute_SHIFTIOP, run_bind, run_pure, rd14]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem slotOffsetAddedFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (slotOffsetAdded c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (slotScaledFrame e)

private theorem step_slotOffsetAdded {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (slotScaled c) = .ok true (slotOffsetAdded c) := by
  let q := stage c (slotScaled c) 8
  have pc : (slotScaled c).regs.get? .PC = some (sitePC c 6) := read_put _ _ _
  refine retireAt e 6 2 (by decide) (by decide) (slotScaledFrame e) pc (sitePC c 8)
    (u := put q .x15 (c.packet + (used c <<< 4))) ?_ ?_
  · change (execute_RTYPE (r 13) (r 15) (r 15) .ADD).run q = _
    have rd13 : (rX_bits (r 13)).run q = .ok (c.packet) q := by
      have atReg : q.regs.get? .x13 = some (c.packet) := by
        simp [q, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    have rd15 : (rX_bits (r 15)).run q = .ok (used c <<< (4 : Nat)) q := by
      have atReg : q.regs.get? .x15 = some (used c <<< (4 : Nat)) := by
        simp [q, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ atReg]
    simp only [execute_RTYPE, run_bind, run_pure, rd13, rd15]
    rw [BitVec.add_comm]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem slotReadyFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (slotReady c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (slotOffsetAddedFrame e)

private theorem step_slotReady {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (slotOffsetAdded c) = .ok true (slotReady c) := by
  let q := stage c (slotOffsetAdded c) 12
  have pc : (slotOffsetAdded c).regs.get? .PC = some (sitePC c 8) := read_put _ _ _
  refine retireAt e 8 4 (by decide) (by decide) (slotOffsetAddedFrame e) pc (sitePC c 12)
    (u := put q .x15 (targetSlot c)) ?_ ?_
  · change (execute_ITYPE 64 (r 15) (r 15) .ADDI).run q = _
    have rd15 : (rX_bits (r 15)).run q = .ok (c.packet + (used c <<< 4)) q := by
      have atReg : q.regs.get? .x15 = some (c.packet + (used c <<< 4)) := by
        simp [q, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ atReg]
    simp only [execute_ITYPE, run_bind, run_pure, rd15]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem kindReadFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (kindRead c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (slotReadyFrame e)

private theorem step_kindRead {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (slotReady c) = .ok true (kindRead c) := by
  let q := stage c (slotReady c) 16
  have pc : (slotReady c).regs.get? .PC = some (sitePC c 12) := read_put _ _ _
  refine retireAt e 12 4 (by decide) (by decide) (slotReadyFrame e) pc (sitePC c 16)
    (u := put q .x16 ((mappedBytes c.map c.kindPtr 1).zeroExtend 64)) ?_ ?_
  · change (execute_LOAD 0 (r 10) (r 16) true 1).run q = _
    have rd10 : (rX_bits (r 10)).run q = .ok (c.kindPtr) q := by
      have atReg : q.regs.get? .x10 = some (c.kindPtr) := by
        simp [q, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ atReg]
    have memory := readMapped1 e (physical := c.kindPhysical) (r 10) c.kindPtr 0 rd10
      (by simpa using e.readKind) (frameStage e _ (slotReadyFrame e)) (fun _ _ => rfl)
    exact executeUnsignedLoad q _ _ _ 1 (by decide) _ (by simpa using memory) rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem generationReadFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (generationRead c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (kindReadFrame e)

private theorem step_generationRead {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (kindRead c) = .ok true (generationRead c) := by
  let q := stage c (kindRead c) 20
  have pc : (kindRead c).regs.get? .PC = some (sitePC c 16) := read_put _ _ _
  refine retireAt e 16 4 (by decide) (by decide) (kindReadFrame e) pc (sitePC c 20)
    (u := put q .x17 ((mappedBytes c.map c.generationPtr 2).zeroExtend 64)) ?_ ?_
  · change (execute_LOAD 0 (r 11) (r 17) true 2).run q = _
    have rd11 : (rX_bits (r 11)).run q = .ok (c.generationPtr) q := by
      have atReg : q.regs.get? .x11 = some (c.generationPtr) := by
        simp [q, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ atReg]
    have memory := readMapped2 e (physical := c.generationPhysical) (r 11) c.generationPtr 0 rd11
      (by simpa using e.readGeneration) (frameStage e _ (kindReadFrame e)) (fun _ _ => rfl)
    exact executeUnsignedLoad q _ _ _ 2 (by decide) _ (by simpa using memory) rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem indexReadFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (indexRead c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (generationReadFrame e)

private theorem step_indexRead {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (generationRead c) = .ok true (indexRead c) := by
  let q := stage c (generationRead c) 24
  have pc : (generationRead c).regs.get? .PC = some (sitePC c 20) := read_put _ _ _
  refine retireAt e 20 4 (by decide) (by decide) (generationReadFrame e) pc (sitePC c 24)
    (u := put q .x5 ((mappedBytes c.map c.slotPtr 4).zeroExtend 64)) ?_ ?_
  · change (execute_LOAD 0 (r 12) (r 5) true 4).run q = _
    have rd12 : (rX_bits (r 12)).run q = .ok (c.slotPtr) q := by
      have atReg : q.regs.get? .x12 = some (c.slotPtr) := by
        simp [q, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ atReg]
    have memory := readMapped4 e (physical := c.slotPhysical) (r 12) c.slotPtr 0 rd12
      (by simpa using e.readSlot) (frameStage e _ (generationReadFrame e)) (fun _ _ => rfl)
    exact executeUnsignedLoad q _ _ _ 4 (by decide) _ (by simpa using memory) rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem generationShiftedFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (generationShifted c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (indexReadFrame e)

private theorem step_generationShifted {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (indexRead c) = .ok true (generationShifted c) := by
  let q := stage c (indexRead c) 26
  have pc : (indexRead c).regs.get? .PC = some (sitePC c 24) := read_put _ _ _
  refine retireAt e 24 2 (by decide) (by decide) (indexReadFrame e) pc (sitePC c 26)
    (u := put q .x17 ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16)) ?_ ?_
  · change (execute_SHIFTIOP 16 (r 17) (r 17) .SLLI).run q = _
    have rd17 : (rX_bits (r 17)).run q = .ok ((mappedBytes c.map c.generationPtr 2).zeroExtend 64) q := by
      have atReg : q.regs.get? .x17 = some ((mappedBytes c.map c.generationPtr 2).zeroExtend 64) := by
        simp [q, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x17 _ atReg]
    simp only [execute_SHIFTIOP, run_bind, run_pure, rd17]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem generationMergedFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (generationMerged c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (generationShiftedFrame e)

private theorem step_generationMerged {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (generationShifted c) = .ok true (generationMerged c) := by
  let q := stage c (generationShifted c) 30
  have pc : (generationShifted c).regs.get? .PC = some (sitePC c 26) := read_put _ _ _
  refine retireAt e 26 4 (by decide) (by decide) (generationShiftedFrame e) pc (sitePC c 30)
    (u := put q .x16 ((mappedBytes c.map c.kindPtr 1).zeroExtend 64 ||| ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16))) ?_ ?_
  · change (execute_RTYPE (r 17) (r 16) (r 16) .OR).run q = _
    have rd17 : (rX_bits (r 17)).run q = .ok ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16) q := by
      have atReg : q.regs.get? .x17 = some ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16) := by
        simp [q, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x17 _ atReg]
    have rd16 : (rX_bits (r 16)).run q = .ok ((mappedBytes c.map c.kindPtr 1).zeroExtend 64) q := by
      have atReg : q.regs.get? .x16 = some ((mappedBytes c.map c.kindPtr 1).zeroExtend 64) := by
        simp [q, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    simp only [execute_RTYPE, run_bind, run_pure, rd17, rd16]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem slotShiftedFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (slotShifted c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (generationMergedFrame e)

private theorem step_slotShifted {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (generationMerged c) = .ok true (slotShifted c) := by
  let q := stage c (generationMerged c) 32
  have pc : (generationMerged c).regs.get? .PC = some (sitePC c 30) := read_put _ _ _
  refine retireAt e 30 2 (by decide) (by decide) (generationMergedFrame e) pc (sitePC c 32)
    (u := put q .x5 ((mappedBytes c.map c.slotPtr 4).zeroExtend 64 <<< 32)) ?_ ?_
  · change (execute_SHIFTIOP 32 (r 5) (r 5) .SLLI).run q = _
    have rd5 : (rX_bits (r 5)).run q = .ok ((mappedBytes c.map c.slotPtr 4).zeroExtend 64) q := by
      have atReg : q.regs.get? .x5 = some ((mappedBytes c.map c.slotPtr 4).zeroExtend 64) := by
        simp [q, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x5 _ atReg]
    simp only [execute_SHIFTIOP, run_bind, run_pure, rd5]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem headerReadyFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (headerReady c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (slotShiftedFrame e)

private theorem step_headerReady {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (slotShifted c) = .ok true (headerReady c) := by
  let q := stage c (slotShifted c) 36
  have pc : (slotShifted c).regs.get? .PC = some (sitePC c 32) := read_put _ _ _
  refine retireAt e 32 4 (by decide) (by decide) (slotShiftedFrame e) pc (sitePC c 36)
    (u := put q .x16 (lo c)) ?_ ?_
  · change (execute_RTYPE (r 5) (r 16) (r 16) .OR).run q = _
    have rd5 : (rX_bits (r 5)).run q = .ok ((mappedBytes c.map c.slotPtr 4).zeroExtend 64 <<< 32) q := by
      have atReg : q.regs.get? .x5 = some ((mappedBytes c.map c.slotPtr 4).zeroExtend 64 <<< 32) := by
        simp [q, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x5 _ atReg]
    have rd16 : (rX_bits (r 16)).run q = .ok ((mappedBytes c.map c.kindPtr 1).zeroExtend 64 ||| ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16)) q := by
      have atReg : q.regs.get? .x16 = some ((mappedBytes c.map c.kindPtr 1).zeroExtend 64 ||| ((mappedBytes c.map c.generationPtr 2).zeroExtend 64 <<< 16)) := by
        simp [q, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    simp only [execute_RTYPE, run_bind, run_pure, rd5, rd16]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem lowStoredFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (lowStored c) :=
  frameStore e _ _ _ e.lowSeparate (headerReadyFrame e)

private theorem step_lowStored {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (headerReady c) = .ok true (lowStored c) := by
  let q := stage c (headerReady c) 40
  have pc : (headerReady c).regs.get? .PC = some (sitePC c 36) := read_put _ _ _
  refine retireAt e 36 4 (by decide) (by decide) (headerReadyFrame e) pc (sitePC c 40)
    (u := patchWord q c.lowPhysical (lo c)) ?_ ?_
  · change (execute_STORE 0 (r 16) (r 15) 8).run q = _
    have rd16 : (rX_bits (r 16)).run q = .ok (lo c) q := by
      have atReg : q.regs.get? .x16 = some (lo c) := by
        simp [q, headerReady, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ atReg]
    have rd15 : (rX_bits (r 15)).run q = .ok (targetSlot c) q := by
      have atReg : q.regs.get? .x15 = some (targetSlot c) := by
        simp [q, headerReady, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ atReg]
    exact storeMapped q (r 16) (r 15) 0 (targetSlot c) c.lowPhysical (lo c) rd15 rd16
      (by change OrdinaryWordWrite q (targetSlot c + 0#64) c.lowPhysical; simpa using e.writeLow q (frameStage e _ (headerReadyFrame e)))
      (by change (targetSlot c + 0#64).toNat % 8 = 0; simpa using e.lowAligned)
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem highStoredFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (highStored c) :=
  frameStore e _ _ _ e.highSeparate (lowStoredFrame e)

private theorem step_highStored {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (lowStored c) = .ok true (highStored c) := by
  let q := stage c (lowStored c) 44
  have pc : (lowStored c).regs.get? .PC = some (sitePC c 40) := read_put _ _ _
  refine retireAt e 40 4 (by decide) (by decide) (lowStoredFrame e) pc (sitePC c 44)
    (u := patchWord q c.highPhysical (hi c)) ?_ ?_
  · change (execute_STORE 8 (r 0) (r 15) 8).run q = _
    have rd0 : (rX_bits (r 0)).run q = .ok 0 q := rfl
    have rd15 : (rX_bits (r 15)).run q = .ok (targetSlot c) q := by
      have atReg : q.regs.get? .x15 = some (targetSlot c) := by
        simp [q, lowStored, headerReady, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ atReg]
    exact storeMapped q (r 0) (r 15) 8 (targetSlot c) c.highPhysical (hi c) rd15 rd0
      (by change OrdinaryWordWrite q (targetSlot c + 8#64) c.highPhysical; simpa using e.writeHigh q (frameStage e _ (lowStoredFrame e)))
      (by change (targetSlot c + 8#64).toNat % 8 = 0; simpa using e.highAligned)
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem countIncrementedFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (countIncremented c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (highStoredFrame e)

private theorem step_countIncremented {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (highStored c) = .ok true (countIncremented c) := by
  let q := stage c (highStored c) 46
  have pc : (highStored c).regs.get? .PC = some (sitePC c 44) := read_put _ _ _
  refine retireAt e 44 2 (by decide) (by decide) (highStoredFrame e) pc (sitePC c 46)
    (u := put q .x14 (used c + 1)) ?_ ?_
  · change (execute_ITYPE 1 (r 14) (r 14) .ADDI).run q = _
    have rd14 : (rX_bits (r 14)).run q = .ok (used c) q := by
      have atReg : q.regs.get? .x14 = some (used c) := by
        simp [q, highStored, lowStored, headerReady, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ atReg]
    simp only [execute_ITYPE, run_bind, run_pure, rd14]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem countStoredFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (countStored c) :=
  frameStore e _ _ _ e.countSeparate (countIncrementedFrame e)

private theorem step_countStored {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (countIncremented c) = .ok true (countStored c) := by
  let q := stage c (countIncremented c) 48
  have pc : (countIncremented c).regs.get? .PC = some (sitePC c 46) := read_put _ _ _
  refine retireAt e 46 2 (by decide) (by decide) (countIncrementedFrame e) pc (sitePC c 48)
    (u := patchWord q c.countPhysical (used c + 1)) ?_ ?_
  · change (execute_STORE 48 (r 14) (r 13) 8).run q = _
    have rd14 : (rX_bits (r 14)).run q = .ok (used c + 1) q := by
      have atReg : q.regs.get? .x14 = some (used c + 1) := by
        simp [q, countIncremented, highStored, lowStored, headerReady, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ atReg]
    have rd13 : (rX_bits (r 13)).run q = .ok (c.packet) q := by
      have atReg : q.regs.get? .x13 = some (c.packet) := by
        simp [q, countIncremented, highStored, lowStored, headerReady, slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg, e.kindReg, e.generationReg, e.slotReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    exact storeMapped q (r 14) (r 13) 48 (c.packet) c.countPhysical (used c + 1) rd13 rd14
      (by change OrdinaryWordWrite q (c.packet + 48#64) c.countPhysical; simpa using e.writeCount q (frameStage e _ (countIncrementedFrame e)))
      (by change (c.packet + 48#64).toNat % 8 = 0; simpa using e.readCount.aligned)
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem statusSetFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (statusSet c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (countStoredFrame e)

private theorem step_statusSet {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (countStored c) = .ok true (statusSet c) := by
  let q := stage c (countStored c) 50
  have pc : (countStored c).regs.get? .PC = some (sitePC c 48) := read_put _ _ _
  refine retireAt e 48 2 (by decide) (by decide) (countStoredFrame e) pc (sitePC c 50)
    (u := put q .x10 (0)) ?_ ?_
  · change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run q = _
    have rd0 : (rX_bits (r 0)).run q = .ok 0 q := rfl
    simp only [execute_ITYPE, run_bind, run_pure, rd0]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem step_returned {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (statusSet c) = .ok true (returned c) := by
  let q := stage c (statusSet c) 52
  have pc : (statusSet c).regs.get? .PC = some (sitePC c 50) := read_put _ _ _
  have frame := frameStage e 52 (statusSetFrame e)
  have link : q.regs.get? .x1 = some c.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans e.targetReg
  refine retireAt e 50 2 (by decide) (by decide) (statusSetFrame e) pc c.target
    (u := put q .nextPC c.target) ?_ (read_put _ _ _)
  change (execute_JALR 0 (r 1) (r 0)).run q = _
  exact run_link_return q _ _ link (read_put _ _ _) e.targetAligned (zca_of_frame frame e.misa)
    (landing_disabled_of_frame frame e.misa e.supervisor e.machine e.privilege)


theorem fetched_retirement {c : Call} (e : Entry c) : run c (returned c) := by
  unfold run
  simp only [retireSteps, run_bind, run_pure, if_true, Bool.true_eq,
    step_countRead e,
    step_slotScaled e,
    step_slotOffsetAdded e,
    step_slotReady e,
    step_kindRead e,
    step_generationRead e,
    step_indexRead e,
    step_generationShifted e,
    step_generationMerged e,
    step_slotShifted e,
    step_headerReady e,
    step_lowStored e,
    step_highStored e,
    step_countIncremented e,
    step_countStored e,
    step_statusSet e,
    step_returned e]

private theorem traceValues {c : Call} (e : Entry c) : publicTrace c =
    [observe (c.initial) 0,
     observe (countRead c) 2,
     observe (slotScaled c) 6,
     observe (slotOffsetAdded c) 8,
     observe (slotReady c) 12,
     observe (kindRead c) 16,
     observe (generationRead c) 20,
     observe (indexRead c) 24,
     observe (generationShifted c) 26,
     observe (generationMerged c) 30,
     observe (slotShifted c) 32,
     observe (headerReady c) 36,
     observe (lowStored c) 40,
     observe (highStored c) 44,
     observe (countIncremented c) 46,
     observe (countStored c) 48,
     observe (statusSet c) 50] := by
  simp [publicTrace, offsets, observe, reads, writes, sitePC, statusSet, countStored, countIncremented, highStored, lowStored, headerReady,
    slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead,
    slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore,
    patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert, e.packetReg,
    e.kindReg, e.generationReg, e.slotReg, e.pc]

theorem observed_retirement {c : Call} (e : Entry c) :
    Observed offsets c.initial (publicTrace c) (returned c) := by
  rw [traceValues e]
  exact .next (step_countRead e) (
    .next (step_slotScaled e) (
    .next (step_slotOffsetAdded e) (
    .next (step_slotReady e) (
    .next (step_kindRead e) (
    .next (step_generationRead e) (
    .next (step_indexRead e) (
    .next (step_generationShifted e) (
    .next (step_generationMerged e) (
    .next (step_slotShifted e) (
    .next (step_headerReady e) (
    .next (step_lowStored e) (
    .next (step_highStored e) (
    .next (step_countIncremented e) (
    .next (step_countStored e) (
    .next (step_statusSet e) (
    .next (step_returned e) (.done _)))))))))))))))))

theorem returned_memory (c : Call) :
    (returned c).mem = (patchWord (patchWord (patchWord c.initial c.lowPhysical (lo c))
      c.highPhysical (hi c)) c.countPhysical (used c + 1)).mem := by rfl

theorem returned_regs (c : Call) (reg : Register)
    (npc : reg ≠ .PC) (nnext : reg ≠ .nextPC) (n10 : reg ≠ .x10)
    (n5 : reg ≠ .x5) (n14 : reg ≠ .x14) (n15 : reg ≠ .x15)
    (n16 : reg ≠ .x16) (n17 : reg ≠ .x17) :
    (returned c).regs.get? reg = c.initial.regs.get? reg := by
  simp [returned, statusSet, countStored, countIncremented, highStored, lowStored, headerReady,
    slotShifted, generationMerged, generationShifted, indexRead, generationRead, kindRead,
    slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore,
    patchRegs, stage, go, put, Std.ExtDHashMap.get?_insert,
    npc.symm, nnext.symm, n10.symm, n5.symm, n14.symm, n15.symm, n16.symm, n17.symm]

theorem returned_status (c : Call) : (returned c).regs.get? .x10 = some 0 := by
  simp [returned, statusSet, finishReg, go, stage, put, Std.ExtDHashMap.get?_insert]

theorem returned_pc (c : Call) : (returned c).regs.get? .PC = some c.target :=
  read_put _ _ _

end Quic.StreamRef.RISCV64
