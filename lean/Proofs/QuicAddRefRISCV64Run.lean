import Proofs.QuicAddRefRISCV64Memory

noncomputable section
namespace Quic.AddRef.RISCV64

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

def countRead (c : Call) : RAMMachine := finishReg c (c.initial) .x12 (used c) 2
def slotScaled (c : Call) : RAMMachine := finishReg c (countRead c) .x13 (used c <<< (4 : Nat)) 6
def slotOffsetAdded (c : Call) : RAMMachine := finishReg c (slotScaled c) .x13 (c.packet + (used c <<< 4)) 8
def slotReady (c : Call) : RAMMachine := finishReg c (slotOffsetAdded c) .x13 (targetSlot c) 12
def lowRead (c : Call) : RAMMachine := finishReg c (slotReady c) .x14 (lo c) 14
def highRead (c : Call) : RAMMachine := finishReg c (lowRead c) .x15 (hi c) 16
def lowStored (c : Call) : RAMMachine := finishStore c (highRead c) c.lowPhysical (lo c) 18
def highStored (c : Call) : RAMMachine := finishStore c (lowStored c) c.highPhysical (hi c) 20
def countIncremented (c : Call) : RAMMachine := finishReg c (highStored c) .x12 (used c + 1) 22
def countStored (c : Call) : RAMMachine := finishStore c (countIncremented c) c.countPhysical (used c + 1) 24
def statusSet (c : Call) : RAMMachine := finishReg c (countStored c) .x10 (0) 26

def returned (c : Call) : RAMMachine :=
  go (put (stage c (statusSet c) 28) .nextPC c.target) c.target

private theorem countReadFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (countRead c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (frame_refl _ _)

private theorem step_countRead {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (c.initial) = .ok true (countRead c) := by
  let q := stage c (c.initial) 2
  have pc : (c.initial).regs.get? .PC = some (sitePC c 0) := by
    simpa [sitePC] using e.pc
  refine retireAt e 0 2 (by decide) (by decide) (frame_refl _ _) pc
    (sitePC c 2) (u := put q .x12 (used c)) ?_ ?_
  · change (execute_LOAD 48 (r 10) (r 12) false 8).run q = _
    have read10 : (rX_bits (r 10)).run q = .ok (c.packet) q := by
      have atReg : q.regs.get? .x10 = some (c.packet) := by
        simp [q, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ atReg]
    have memory := readMapped e (physical := c.countPhysical) (r 10) c.packet 48 read10
      (by simpa using e.readCount) (frameStage e _ (frame_refl _ _)) (fun _ _ => rfl)
    exact executeLoad q _ _ _ 48 (used c) (by simpa [used, lo, hi] using memory) rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem slotScaledFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (slotScaled c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (countReadFrame e)

private theorem step_slotScaled {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (countRead c) = .ok true (slotScaled c) := by
  let q := stage c (countRead c) 6
  have pc : (countRead c).regs.get? .PC = some (sitePC c 2) := by
    exact read_put _ _ _
  refine retireAt e 2 4 (by decide) (by decide) (countReadFrame e) pc
    (sitePC c 6) (u := put q .x13 (used c <<< (4 : Nat))) ?_ ?_
  · change (execute_SHIFTIOP 4 (r 12) (r 13) .SLLI).run q = _
    have read12 : (rX_bits (r 12)).run q = .ok (used c) q := by
      have atReg : q.regs.get? .x12 = some (used c) := by
        simp [q, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ atReg]
    simp only [execute_SHIFTIOP, run_bind, run_pure, read12]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem slotOffsetAddedFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (slotOffsetAdded c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (slotScaledFrame e)

private theorem step_slotOffsetAdded {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (slotScaled c) = .ok true (slotOffsetAdded c) := by
  let q := stage c (slotScaled c) 8
  have pc : (slotScaled c).regs.get? .PC = some (sitePC c 6) := by
    exact read_put _ _ _
  refine retireAt e 6 2 (by decide) (by decide) (slotScaledFrame e) pc
    (sitePC c 8) (u := put q .x13 (c.packet + (used c <<< 4))) ?_ ?_
  · change (execute_RTYPE (r 10) (r 13) (r 13) .ADD).run q = _
    have read10 : (rX_bits (r 10)).run q = .ok (c.packet) q := by
      have atReg : q.regs.get? .x10 = some (c.packet) := by
        simp [q, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ atReg]

    have read13 : (rX_bits (r 13)).run q = .ok (used c <<< (4 : Nat)) q := by
      have atReg : q.regs.get? .x13 = some (used c <<< (4 : Nat)) := by
        simp [q, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    simp only [execute_RTYPE, run_bind, run_pure, read10, read13]
    rw [BitVec.add_comm]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem slotReadyFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (slotReady c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (slotOffsetAddedFrame e)

private theorem step_slotReady {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (slotOffsetAdded c) = .ok true (slotReady c) := by
  let q := stage c (slotOffsetAdded c) 12
  have pc : (slotOffsetAdded c).regs.get? .PC = some (sitePC c 8) := by
    exact read_put _ _ _
  refine retireAt e 8 4 (by decide) (by decide) (slotOffsetAddedFrame e) pc
    (sitePC c 12) (u := put q .x13 (targetSlot c)) ?_ ?_
  · change (execute_ITYPE 64 (r 13) (r 13) .ADDI).run q = _
    have read13 : (rX_bits (r 13)).run q = .ok (c.packet + (used c <<< 4)) q := by
      have atReg : q.regs.get? .x13 = some (c.packet + (used c <<< 4)) := by
        simp [q, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    simp only [execute_ITYPE, run_bind, run_pure, read13]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem lowReadFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (lowRead c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (slotReadyFrame e)

private theorem step_lowRead {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (slotReady c) = .ok true (lowRead c) := by
  let q := stage c (slotReady c) 14
  have pc : (slotReady c).regs.get? .PC = some (sitePC c 12) := by
    exact read_put _ _ _
  refine retireAt e 12 2 (by decide) (by decide) (slotReadyFrame e) pc
    (sitePC c 14) (u := put q .x14 (lo c)) ?_ ?_
  · change (execute_LOAD 0 (r 11) (r 14) false 8).run q = _
    have read11 : (rX_bits (r 11)).run q = .ok (c.input) q := by
      have atReg : q.regs.get? .x11 = some (c.input) := by
        simp [q, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ atReg]
    have memory := readMapped e (physical := c.inputLowPhysical) (r 11) c.input 0 read11
      (by simpa using e.readLow) (frameStage e _ (slotReadyFrame e)) (fun _ _ => rfl)
    exact executeLoad q _ _ _ 0 (lo c) (by simpa [used, lo, hi] using memory) rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem highReadFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (highRead c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (lowReadFrame e)

private theorem step_highRead {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (lowRead c) = .ok true (highRead c) := by
  let q := stage c (lowRead c) 16
  have pc : (lowRead c).regs.get? .PC = some (sitePC c 14) := by
    exact read_put _ _ _
  refine retireAt e 14 2 (by decide) (by decide) (lowReadFrame e) pc
    (sitePC c 16) (u := put q .x15 (hi c)) ?_ ?_
  · change (execute_LOAD 8 (r 11) (r 15) false 8).run q = _
    have read11 : (rX_bits (r 11)).run q = .ok (c.input) q := by
      have atReg : q.regs.get? .x11 = some (c.input) := by
        simp [q, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ atReg]
    have memory := readMapped e (physical := c.inputHighPhysical) (r 11) c.input 8 read11
      (by simpa using e.readHigh) (frameStage e _ (lowReadFrame e)) (fun _ _ => rfl)
    exact executeLoad q _ _ _ 8 (hi c) (by simpa [used, lo, hi] using memory) rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem lowStoredFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (lowStored c) :=
  frameStore e _ _ _ e.lowSeparate (highReadFrame e)

private theorem step_lowStored {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (highRead c) = .ok true (lowStored c) := by
  let q := stage c (highRead c) 18
  have pc : (highRead c).regs.get? .PC = some (sitePC c 16) := by
    exact read_put _ _ _
  refine retireAt e 16 2 (by decide) (by decide) (highReadFrame e) pc
    (sitePC c 18) (u := patchWord q c.lowPhysical (lo c)) ?_ ?_
  · change (execute_STORE 0 (r 14) (r 13) 8).run q = _
    have read14 : (rX_bits (r 14)).run q = .ok (lo c) q := by
      have atReg : q.regs.get? .x14 = some (lo c) := by
        simp [q, highRead, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ atReg]

    have read13 : (rX_bits (r 13)).run q = .ok (targetSlot c) q := by
      have atReg : q.regs.get? .x13 = some (targetSlot c) := by
        simp [q, highRead, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    exact storeMapped q (r 14) (r 13) 0 (targetSlot c) c.lowPhysical (lo c) read13 read14
      (by change OrdinaryWordWrite q (targetSlot c + 0#64) c.lowPhysical; rw [BitVec.add_zero]; exact e.writeLow q (frameStage e _ (highReadFrame e)))
      (by change (targetSlot c + 0#64).toNat % 8 = 0; rw [BitVec.add_zero]; exact e.lowAligned)
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem highStoredFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (highStored c) :=
  frameStore e _ _ _ e.highSeparate (lowStoredFrame e)

private theorem step_highStored {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (lowStored c) = .ok true (highStored c) := by
  let q := stage c (lowStored c) 20
  have pc : (lowStored c).regs.get? .PC = some (sitePC c 18) := by
    exact read_put _ _ _
  refine retireAt e 18 2 (by decide) (by decide) (lowStoredFrame e) pc
    (sitePC c 20) (u := patchWord q c.highPhysical (hi c)) ?_ ?_
  · change (execute_STORE 8 (r 15) (r 13) 8).run q = _
    have read15 : (rX_bits (r 15)).run q = .ok (hi c) q := by
      have atReg : q.regs.get? .x15 = some (hi c) := by
        simp [q, lowStored, highRead, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ atReg]

    have read13 : (rX_bits (r 13)).run q = .ok (targetSlot c) q := by
      have atReg : q.regs.get? .x13 = some (targetSlot c) := by
        simp [q, lowStored, highRead, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ atReg]
    exact storeMapped q (r 15) (r 13) 8 (targetSlot c) c.highPhysical (hi c) read13 read15
      (by exact e.writeHigh q (frameStage e _ (lowStoredFrame e))) (by exact e.highAligned)
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem countIncrementedFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (countIncremented c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (highStoredFrame e)

private theorem step_countIncremented {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (highStored c) = .ok true (countIncremented c) := by
  let q := stage c (highStored c) 22
  have pc : (highStored c).regs.get? .PC = some (sitePC c 20) := by
    exact read_put _ _ _
  refine retireAt e 20 2 (by decide) (by decide) (highStoredFrame e) pc
    (sitePC c 22) (u := put q .x12 (used c + 1)) ?_ ?_
  · change (execute_ITYPE 1 (r 12) (r 12) .ADDI).run q = _
    have read12 : (rX_bits (r 12)).run q = .ok (used c) q := by
      have atReg : q.regs.get? .x12 = some (used c) := by
        simp [q, highStored, lowStored, highRead, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ atReg]
    simp only [execute_ITYPE, run_bind, run_pure, read12]
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem countStoredFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (countStored c) :=
  frameStore e _ _ _ e.countSeparate (countIncrementedFrame e)

private theorem step_countStored {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (countIncremented c) = .ok true (countStored c) := by
  let q := stage c (countIncremented c) 24
  have pc : (countIncremented c).regs.get? .PC = some (sitePC c 22) := by
    exact read_put _ _ _
  refine retireAt e 22 2 (by decide) (by decide) (countIncrementedFrame e) pc
    (sitePC c 24) (u := patchWord q c.countPhysical (used c + 1)) ?_ ?_
  · change (execute_STORE 48 (r 12) (r 10) 8).run q = _
    have read12 : (rX_bits (r 12)).run q = .ok (used c + 1) q := by
      have atReg : q.regs.get? .x12 = some (used c + 1) := by
        simp [q, countIncremented, highStored, lowStored, highRead, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ atReg]

    have read10 : (rX_bits (r 10)).run q = .ok (c.packet) q := by
      have atReg : q.regs.get? .x10 = some (c.packet) := by
        simp [q, countIncremented, highStored, lowStored, highRead, lowRead, slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore, patchRegs, stage, go, put,
          Std.ExtDHashMap.get?_insert, e.packetReg, e.inputReg]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ atReg]
    exact storeMapped q (r 12) (r 10) 48 (c.packet) c.countPhysical (used c + 1) read10 read12
      (by simpa using e.writeCount q (frameStage e _ (countIncrementedFrame e)))
      (by simpa using e.readCount.aligned)
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]

private theorem statusSetFrame {c : Call} (e : Entry c) :
    ProtectedFrame e.footprint c.initial (statusSet c) :=
  frameReg e _ _ _ (by simp [ScratchRegister]) (countStoredFrame e)

private theorem step_statusSet {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (countStored c) = .ok true (statusSet c) := by
  let q := stage c (countStored c) 26
  have pc : (countStored c).regs.get? .PC = some (sitePC c 24) := by
    exact read_put _ _ _
  refine retireAt e 24 2 (by decide) (by decide) (countStoredFrame e) pc
    (sitePC c 26) (u := put q .x10 (0)) ?_ ?_
  · change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run q = _
    rfl
  · simp [q, stage, put, patchRegs, Std.ExtDHashMap.get?_insert]


private theorem step_returned {c : Call} (e : Entry c) :
    (retireFetched executeSite).run (statusSet c) = .ok true (returned c) := by
  let q := stage c (statusSet c) 28
  have pc : (statusSet c).regs.get? .PC = some (sitePC c 26) := read_put _ _ _
  have frame := frameStage e 28 (statusSetFrame e)
  have link : q.regs.get? .x1 = some c.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans e.targetReg
  refine retireAt e 26 2 (by decide) (by decide) (statusSetFrame e) pc c.target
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
   step_lowRead e,
   step_highRead e,
   step_lowStored e,
   step_highStored e,
   step_countIncremented e,
   step_countStored e,
   step_statusSet e, step_returned e]


private theorem traceValues {c : Call} (e : Entry c) : publicTrace c =
    [observe (c.initial) 0,
    observe (countRead c) 2,
    observe (slotScaled c) 6,
    observe (slotOffsetAdded c) 8,
    observe (slotReady c) 12,
    observe (lowRead c) 14,
    observe (highRead c) 16,
    observe (lowStored c) 18,
    observe (highStored c) 20,
    observe (countIncremented c) 22,
    observe (countStored c) 24,
    observe (statusSet c) 26] := by
  simp [publicTrace, offsets, observe, reads, writes, sitePC, returned, statusSet, countStored,
    countIncremented, highStored, lowStored, highRead, lowRead, slotReady, slotOffsetAdded,
    slotScaled, countRead, finishReg, finishStore, go, stage, patchRegs, put,
    Std.ExtDHashMap.get?_insert, e.pc, e.packetReg, e.inputReg]

theorem observed_retirement {c : Call} (e : Entry c) :
    Observed offsets c.initial (publicTrace c) (returned c) := by
  rw [traceValues e]
  refine .next (step_countRead e) (
    .next (step_slotScaled e) (
    .next (step_slotOffsetAdded e) (
    .next (step_slotReady e) (
    .next (step_lowRead e) (
    .next (step_highRead e) (
    .next (step_lowStored e) (
    .next (step_highStored e) (
    .next (step_countIncremented e) (
    .next (step_countStored e) (
    .next (step_statusSet e) (
    .next (step_returned e) (.done _))))))))))))

theorem returned_memory (c : Call) :
    (returned c).mem = (patchWord (patchWord (patchWord c.initial c.lowPhysical (lo c))
      c.highPhysical (hi c)) c.countPhysical (used c + 1)).mem := by rfl

theorem returned_regs (c : Call) (reg : Register)
    (npc : reg ≠ .PC) (nnext : reg ≠ .nextPC) (n10 : reg ≠ .x10)
    (n12 : reg ≠ .x12) (n13 : reg ≠ .x13) (n14 : reg ≠ .x14) (n15 : reg ≠ .x15) :
    (returned c).regs.get? reg = c.initial.regs.get? reg := by
  simp [returned, statusSet, countStored, countIncremented, highStored, lowStored, highRead, lowRead,
    slotReady, slotOffsetAdded, slotScaled, countRead, finishReg, finishStore,
    go, stage, patchRegs, put, Std.ExtDHashMap.get?_insert, npc.symm, nnext.symm, n10.symm, n12.symm, n13.symm, n14.symm, n15.symm]

theorem returned_status (c : Call) : (returned c).regs.get? .x10 = some 0 := by
  simp [returned, statusSet, finishReg, go, stage, put, Std.ExtDHashMap.get?_insert]

theorem returned_pc (c : Call) : (returned c).regs.get? .PC = some c.target :=
  read_put _ _ _

end Quic.AddRef.RISCV64
