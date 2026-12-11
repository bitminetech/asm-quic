import Expected.QuicSetLossTimerARM64
import Proofs.QuicRd8ARM64

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.Rd8.ARM64 (compareFlags compareCarry)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

theorem fetchedAt {base : Word} {s t final : State} {i : Instr} {events : List Event}
    {event : Event} (index : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base index) (decodeInstruction : decode words[index.val] = some i)
    (observation : observe s i = event) (execution : (program base).evalInst i s = t)
    (tail : Fetched (program base) t events final) :
    Fetched (program base) s (event :: events) final := by
  rw [← observation]
  refine .next running ?_ (execution ▸ tail)
  obtain ⟨aligned, executable, word⟩ := loaded index
  rw [pc]
  simp only [program, Program.fetchMem, aligned, executable, word, decodeInstruction, Bool.not_true, if_false,
    ne_eq, not_true_eq_false]
  rfl

private theorem slotLoad (base : Word) (s : State)
    (alignment : s.spAligned = true) (permission : s.mem.canRead (s.sp + 56) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x0 (.Offset .sp 56)) s =
      (s.writeReg64 .x0 (s.mem.read64 (s.sp + 56))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  change (if !(s.mem.canRead (s.sp + 56) 8) then _ else _) = _
  rw [permission]
  rfl

private theorem moveAfterLoad (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADD .x0 (.gpr 19) .x0 .LSL 0) s =
      (s.writeReg64 .x0 (ptr s 19 + ptr s 0)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, State.readReg,
    State.writeReg, ptr, State.readReg64, noCarryAdd]

private theorem selectMin (base : Word) (s : State) (flags : s.pstate = compareFlags (ptr s 9) (ptr s 21)) :
    (program base).evalInst (.condSelect .W64 .CSEL (.gpr 21) (.gpr 9) (.gpr 21) .CC) s =
      (s.writeReg64 (.gpr 21) (earlier (ptr s 9) (ptr s 21))).advancePC := by
  have key : s.pstate.c = false ↔ (ptr s 9).toNat < (ptr s 21).toNat := by
    simp [flags, compareCarry]
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, earlier, key, State.readReg]
  split <;> rfl

private theorem indexLt (x : Word) (bound : x.toNat < 3) :
    (x + 1).toNat < 3 ↔ x.toNat < 2 := by
  rw [BitVec.toNat_add]
  change (x.toNat + 1) % (2 ^ 64) < 3 ↔ x.toNat < 2
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem loss_step_equal : LossStepExpected := by
  intro base s e
  let x := s.mem.read64 (s.sp + 56)
  let a := ptr s 19 + x
  let input := s.mem.read64 (lossReadAddress s)
  let minimum := earlier input (ptr s 21)
  let next := ptr s 20 + 1
  let s14 := (s.writeReg64 .x0 x).setPC (addr base 14)
  let s15 := (s14.writeReg64 .x0 a).setPC (addr base 15)
  let s16 := (s15.writeReg64 (.gpr 9) input).setPC (addr base 16)
  let s17 := (s16.setPState (compareFlags input (ptr s 21))).setPC (addr base 17)
  let s18 := (s17.writeReg64 (.gpr 21) minimum).setPC (addr base 18)
  let s19 := (s18.writeReg64 (.gpr 20) next).setPC (addr base 19)
  let s20 := (s19.setPState (compareFlags next 3)).setPC (addr base 20)
  let t := s20.setPC (addr base (if (ptr s 20).toNat < 2 then 8 else 21))
  have stackAlign : s.spAligned = true := by
    have mask : s.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact e.stackAligned
    simp [State.spAligned, mask]
  have outputReadable : s15.mem.canRead (ptr s15 0 + 56) 8 = true := by
    change s.mem.canRead (a + 56) 8 = true
    exact e.lossReadable
  refine ⟨t, ?_, rfl, e.running, rfl, rfl, rfl, rfl, rfl⟩
  change Fetched (program base) s
    [(addr base 13, [(s.sp + 56, 8)], []), (addr base 14, [], []),
     (addr base 15, [(lossReadAddress s, 8)], []), (addr base 16, [], []),
     (addr base 17, [], []), (addr base 18, [], []), (addr base 19, [], []),
     (addr base 20, [], [])] t
  refine fetchedAt ⟨13, by decide⟩ e.image e.running e.pc
    (i := .ldr .W64 .X64 false .x0 (.Offset .sp 56)) (by decide +kernel)
    (by simp [observe, Quic.PTOPeriod.ARM64.observe, e.pc]) (t := s14) ?_ ?_
  · rw [slotLoad _ _ stackAlign e.slotReadable]
    simp [s14, x, addr, e.pc, State.advancePC, State.setPC, State.writeReg64, State.writeReg, BitVec.add_assoc]
  refine fetchedAt ⟨14, by decide⟩ e.image e.running rfl
    (i := .addSubShift .W64 .ADD .x0 (.gpr 19) .x0 .LSL 0) (by decide +kernel)
    rfl (t := s15) ?_ ?_
  · rw [moveAfterLoad]
    simp [s15, s14, a, addr, ptr, State.advancePC, State.setPC, State.writeReg64,
      State.writeReg, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  refine fetchedAt ⟨15, by decide⟩ e.image e.running rfl
    (i := .ldr .W64 .X64 false (.gpr 9) (.Offset .x0 56)) (by decide +kernel)
    rfl (t := s16) ?_ ?_
  · have h := Quic.Rd8.ARM64.wordLoad base s15 9 0 56 outputReadable
    simpa [s16, s15, s14, a, x, input, lossReadAddress, spaceLossOffset, addr, ptr,
      State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc] using h
  refine fetchedAt ⟨16, by decide⟩ e.image e.running rfl
    (i := .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 21) .LSL 0) (by decide +kernel)
    rfl (t := s17) ?_ ?_
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags,
      s17, s16, s15, s14, addr, ptr, State.advancePC, State.setPC, State.writeReg64,
      State.writeReg, State.readReg, State.readReg64, State.setPState, RegFile.read, RegFile.write,
      BitVec.add_assoc]
  refine fetchedAt ⟨17, by decide⟩ e.image e.running rfl
    (i := .condSelect .W64 .CSEL (.gpr 21) (.gpr 9) (.gpr 21) .CC) (by decide +kernel)
    rfl (t := s18) ?_ ?_
  · rw [selectMin _ _ (by rfl)]
    simp [s18, s17, s16, s15, s14, minimum, addr, ptr, State.advancePC, State.setPC,
      State.writeReg64, State.writeReg, State.readReg64, State.setPState, RegFile.read, RegFile.write,
      BitVec.add_assoc]
  refine fetchedAt ⟨18, by decide⟩ e.image e.running rfl
    (i := .addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1 false) (by decide +kernel)
    rfl (t := s19) ?_ ?_
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, s19, s18, s17, s16, s15, s14,
      next, addr, ptr, State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg,
      State.readReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  refine fetchedAt ⟨19, by decide⟩ e.image e.running rfl
    (i := .addSubImm .W64 .SUBS .xzr (.gpr 20) 3 false) (by decide +kernel)
    rfl (t := s20) ?_ ?_
  · simp [Program.evalInst, execInstWithSvc, evalAddSub, compareFlags, s20, s19, addr, ptr,
      State.advancePC, State.setPC, State.writeReg64, State.writeReg, State.readReg, State.readReg64,
      State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  refine fetchedAt ⟨20, by decide⟩ e.image e.running rfl (i := .bCond .CC (-48))
    (by decide +kernel) rfl (t := t) ?_ (.done _)
  have flags : s20.pstate = compareFlags next 3 := rfl
  have test := indexLt (ptr s 20) e.spaceIndex
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry]
  change (if (!(decide (3 ≤ next.toNat))) = true then s20.setPC (s20.pc + (-48)) else s20.advancePC) = t
  by_cases continues : (ptr s 20#5).toNat < 2
  · have less := test.mpr continues
    have notGe : ¬3 ≤ next.toNat := Nat.not_le.mpr less
    simp [continues, notGe, s20, t, addr, State.setPC, State.setPState, BitVec.add_assoc]
  · have ge : 3 ≤ next.toNat := Nat.le_of_not_gt (fun h => continues (test.mp h))
    simp [continues, ge, s20, t, addr, State.setPC, State.setPState, State.advancePC, BitVec.add_assoc]

end Quic.SetLossTimer.ARM64
