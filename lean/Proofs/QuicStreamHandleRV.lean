import Expected.QuicStreamHandleRV
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000

theorem wrapper_bytes :
    Linked.image .linuxRV =
      words.flatMap fun word => (List.range 4).map fun i =>
        UInt8.ofBitVec (word.extractLsb' (8 * i) 8) := by
  decide +kernel

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem decode_linked : DecodeExpected := by
  intro s i landing
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    change (encdec_backwards words[i.val]!).run s = .ok (instruction i.val) s
    rw [h]
    unfold encdec_backwards
    simp (config := {decide := true}) only [words, instruction, List.getElem!_cons_zero,
      List.getElem!_cons_succ, ↓run_bind, ↓run_pure, decode_register, pause_enabled, landing, ↓reduceIte]
    rfl

end Quic.StreamHandle.RISCV64

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

-- Scalar instruction and memory effects shared with QuicPhaseStartRISCV64Prefix.
private theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + offset = address) (word : Address) :
    (vmem_write baseReg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

private theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg baseReg 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned baseReg pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

private theorem add_immediate {s t : RAMMachine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value + imm.signExtend 64)).run s = .ok () t) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_ITYPE, run_bind, run_pure, read]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, written]
  rfl

private theorem jump_link {s : RAMMachine} (imm : BitVec 21) (pc fall : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + imm.signExtend 64)) .x1 fall) := by
  have jump := permit_jump s (pc + imm.signExtend 64) aligned compressed
  simp only [execute_JAL, get_next_pc, run_bind,
    run_read s .nextPC fall atNext, run_read s .PC pc atPC,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump]
  rfl


private theorem wordRegs (s : RAMMachine) (a v : Address) : (patchWord s a v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s with
  | nil => rfl
  | cons i tail step => exact step _

private theorem addFour (c : Call) (i : Nat) : site c i + 4#64 = site c (i + 1) := by
  unfold site
  rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private theorem initialPC {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    ∀ i < 11, (stage c i).regs.get? .PC = some (site c i) := by
  intro i hi
  cases i with
  | zero => simpa [stage, site] using e.pc
  | succ n =>
    have h : n ≠ 10 := by omega
    simp [stage, retireDestination, h, put, Std.ExtDHashMap.get?_insert]

private theorem execute0 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 0)).run (beforeEffect c 0) =
      .ok (.Retire_Success ()) (effect c 0 (beforeEffect c 0)) := by
  have raw2 : (beforeEffect c 0).regs.get? .x2 = some (c.stack) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, e.stack]
  have read2 : (rX_bits (.Regidx 2)).run (beforeEffect c 0) =
      .ok (c.stack) (beforeEffect c 0) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw2]
  change (execute_ITYPE (-32#12) (.Regidx 2) (.Regidx 2) .ADDI).run _ = _
  apply add_immediate _ _ _ (c.stack) read2
  have frameEq : c.stack + (-32#12).signExtend 64 = frame c := by
    unfold frame
    rw [show (-32#12).signExtend 64 = -32#64 by decide +kernel]
    bv_omega
  rw [frameEq]
  rfl

private theorem execute1 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 1)).run (beforeEffect c 1) =
      .ok (.Retire_Success ()) (effect c 1 (beforeEffect c 1)) := by
  have raw2 : (beforeEffect c 1).regs.get? .x2 = some (frame c) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination]
  have read2 : (rX_bits (.Regidx 2)).run (beforeEffect c 1) =
      .ok (frame c) (beforeEffect c 1) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw2]
  have raw1 : (beforeEffect c 1).regs.get? .x1 = some (c.continuation) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, e.continuation]
  have read1 : (rX_bits (.Regidx 1)).run (beforeEffect c 1) =
      .ok (c.continuation) (beforeEffect c 1) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x1 _ raw1]
  have alignNat : (frame c).toNat = c.stack.toNat - 32 :=
    BitVec.toNat_sub_of_le (x := c.stack) (y := 32#64) e.limitStack
  have valid : (frame c + 24).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, alignNat]
    have := c.stack.isLt
    have := e.limitStack
    have := e.alignedStack
    change (c.stack.toNat - 32 + 24) % 2^64 % 8 = 0
    omega
  have addr : frame c + sign_extend (m := 64) (24#12) = frame c + 24 := rfl
  exact run_store_word (.Regidx 1) 24 e.linkStore valid (.Regidx 2) read2 addr read1

private theorem execute2 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 2)).run (beforeEffect c 2) =
      .ok (.Retire_Success ()) (effect c 2 (beforeEffect c 2)) := by
  have raw10 : (beforeEffect c 2).regs.get? .x10 = some (c.state) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, e.state]
  have read10 : (rX_bits (.Regidx 10)).run (beforeEffect c 2) =
      .ok (c.state) (beforeEffect c 2) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ raw10]
  have raw11 : (beforeEffect c 2).regs.get? .x11 = some (c.stream) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, e.stream]
  have read11 : (rX_bits (.Regidx 11)).run (beforeEffect c 2) =
      .ok (c.stream) (beforeEffect c 2) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ raw11]
  change (execute_RTYPE (.Regidx 10#5) (.Regidx 11#5) (.Regidx 5#5) .SUB).run _ = _
  change (rX_bits (.Regidx 10#5)).run _ = _ at read10
  change (rX_bits (.Regidx 11#5)).run _ = _ at read11
  simp only [execute_RTYPE, run_bind, run_pure]
  simp only [read11, read10]

  rfl

private theorem execute3 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 3)).run (beforeEffect c 3) =
      .ok (.Retire_Success ()) (effect c 3 (beforeEffect c 3)) := by
  have raw2 : (beforeEffect c 3).regs.get? .x2 = some (frame c) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination]
  have read2 : (rX_bits (.Regidx 2)).run (beforeEffect c 3) =
      .ok (frame c) (beforeEffect c 3) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw2]
  have raw5 : (beforeEffect c 3).regs.get? .x5 = some (c.stream - c.state) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination]
  have read5 : (rX_bits (.Regidx 5)).run (beforeEffect c 3) =
      .ok (c.stream - c.state) (beforeEffect c 3) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x5 _ raw5]
  have alignNat : (frame c).toNat = c.stack.toNat - 32 :=
    BitVec.toNat_sub_of_le (x := c.stack) (y := 32#64) e.limitStack
  have valid : (frame c + 0).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, alignNat]
    have := c.stack.isLt
    have := e.limitStack
    have := e.alignedStack
    change (c.stack.toNat - 32 + 0) % 2^64 % 8 = 0
    omega
  have addr : frame c + sign_extend (m := 64) (0#12) = frame c := by
    change frame c + 0#64 = frame c
    exact BitVec.add_zero _
  have focus : (frame c).toNat % 8 = 0 := by
    change (frame c + 0#64).toNat % 8 = 0 at valid
    rwa [BitVec.add_zero] at valid
  exact run_store_word (.Regidx 5) 0 e.slotStore focus (.Regidx 2) read2 addr read5

private theorem execute4 {c : Call} {m : LinuxMapping} (_e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 4)).run (beforeEffect c 4) =
      .ok (.Retire_Success ()) (effect c 4 (beforeEffect c 4)) := by
  have read0 : (rX_bits (.Regidx 0)).run (beforeEffect c 4) = .ok 0 (beforeEffect c 4) := rfl
  change (execute_ITYPE (352) (.Regidx 0) (.Regidx 5) .ADDI).run _ = _
  apply add_immediate _ _ _ (0) read0
  rfl

private theorem execute5 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 5)).run (beforeEffect c 5) =
      .ok (.Retire_Success ()) (effect c 5 (beforeEffect c 5)) := by
  have raw2 : (beforeEffect c 5).regs.get? .x2 = some (frame c) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination]
  have read2 : (rX_bits (.Regidx 2)).run (beforeEffect c 5) =
      .ok (frame c) (beforeEffect c 5) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw2]
  have raw5 : (beforeEffect c 5).regs.get? .x5 = some (352) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination]
  have read5 : (rX_bits (.Regidx 5)).run (beforeEffect c 5) =
      .ok (352) (beforeEffect c 5) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x5 _ raw5]
  have alignNat : (frame c).toNat = c.stack.toNat - 32 :=
    BitVec.toNat_sub_of_le (x := c.stack) (y := 32#64) e.limitStack
  have valid : (frame c + 8).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, alignNat]
    have := c.stack.isLt
    have := e.limitStack
    have := e.alignedStack
    change (c.stack.toNat - 32 + 8) % 2^64 % 8 = 0
    omega
  have addr : frame c + sign_extend (m := 64) (8#12) = frame c + 8 := rfl
  exact run_store_word (.Regidx 5) 8 e.strideStore valid (.Regidx 2) read2 addr read5

private theorem execute6 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 6)).run (beforeEffect c 6) =
      .ok (.Retire_Success ()) (effect c 6 (beforeEffect c 6)) := by
  have raw12 : (beforeEffect c 6).regs.get? .x12 = some (c.output) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, e.output]
  have read12 : (rX_bits (.Regidx 12)).run (beforeEffect c 6) =
      .ok (c.output) (beforeEffect c 6) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ raw12]
  change (execute_ITYPE (0#12) (.Regidx 12) (.Regidx 14) .ADDI).run _ = _
  apply add_immediate _ _ _ (c.output) read12
  rw [show (0#12).signExtend 64 = 0#64 by decide +kernel, BitVec.add_zero]
  rfl

private theorem execute7 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 7)).run (beforeEffect c 7) =
      .ok (.Retire_Success ()) (effect c 7 (beforeEffect c 7)) := by
  have raw10 : (beforeEffect c 7).regs.get? .x10 = some (c.state) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, e.state]
  have read10 : (rX_bits (.Regidx 10)).run (beforeEffect c 7) =
      .ok (c.state) (beforeEffect c 7) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ raw10]
  change (execute_ITYPE (928) (.Regidx 10) (.Regidx 11) .ADDI).run _ = _
  apply add_immediate _ _ _ (c.state) read10
  rfl

private theorem execute8 {c : Call} {m : LinuxMapping} (_e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 8)).run (beforeEffect c 8) =
      .ok (.Retire_Success ()) (effect c 8 (beforeEffect c 8)) := by
  have raw2 : (beforeEffect c 8).regs.get? .x2 = some (frame c) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination]
  have read2 : (rX_bits (.Regidx 2)).run (beforeEffect c 8) =
      .ok (frame c) (beforeEffect c 8) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw2]
  change (execute_ITYPE (8) (.Regidx 2) (.Regidx 12) .ADDI).run _ = _
  apply add_immediate _ _ _ (frame c) read2
  rfl

private theorem execute9 {c : Call} {m : LinuxMapping} (_e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 9)).run (beforeEffect c 9) =
      .ok (.Retire_Success ()) (effect c 9 (beforeEffect c 9)) := by
  have raw2 : (beforeEffect c 9).regs.get? .x2 = some (frame c) := by
    simp [beforeEffect, stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination]
  have read2 : (rX_bits (.Regidx 2)).run (beforeEffect c 9) =
      .ok (frame c) (beforeEffect c 9) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw2]
  change (execute_ITYPE (0#12) (.Regidx 2) (.Regidx 13) .ADDI).run _ = _
  apply add_immediate _ _ _ (frame c) read2
  rw [show (0#12).signExtend 64 = 0#64 by decide +kernel, BitVec.add_zero]
  rfl

private theorem execute10 {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    (Quic.Handle.RISCV64.executeSite (instruction 10)).run (beforeEffect c 10) =
      .ok (.Retire_Success ()) (effect c 10 (beforeEffect c 10)) := by
  have branch : site c 10 + (-392#21).signExtend 64 = c.base - 352 := by
    unfold site
    rw [show (-392#21).signExtend 64 = -392#64 by decide +kernel]
    bv_omega
  have aligned : Sail.BitVec.access (site c 10 + (-392#21).signExtend 64) 0 = 0#1 := branch ▸ e.callAligned
  have pc : (beforeEffect c 10).regs.get? .PC = some (site c 10) := by
    simpa [beforeEffect, put, Std.ExtDHashMap.get?_insert] using initialPC e 10 (by decide)
  have next : (beforeEffect c 10).regs.get? .nextPC = some (site c 10 + 4#64) := by
    simp [beforeEffect, put, Std.ExtDHashMap.get?_insert]
  have jump := jump_link (-392#21) (site c 10) (site c 10 + 4#64) pc next aligned e.callCompressed
  rw [branch] at jump
  exact jump

private theorem executeAt {c : Call} {m : LinuxMapping} (e : SetupEntry c m) (i : Nat)
    (h : i < 11) :
    (Quic.Handle.RISCV64.executeSite (instruction i)).run (beforeEffect c i) =
      .ok (.Retire_Success ()) (effect c i (beforeEffect c i)) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact execute0 e
  · exact execute1 e
  · exact execute2 e
  · exact execute3 e
  · exact execute4 e
  · exact execute5 e
  · exact execute6 e
  · exact execute7 e
  · exact execute8 e
  · exact execute9 e
  · exact execute10 e

private theorem retired {c : Call} {m : LinuxMapping} (e : SetupEntry c m) (i : Nat)
    (hi : i < 11) :
    (retireFetched Quic.Handle.RISCV64.executeSite).run (stage c i) = .ok true (stage c (i + 1)) := by
  have split : isRVC (lowHalf i) = false ∧ BitVec.append (highHalf i) (lowHalf i) = words[i]! := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have fetched := fetch_from_mapping (site c i) (lowHalf i) (highHalf i) (initialPC e i hi)
    (e.codeAligned i hi) (e.compressedEnabled i hi) (initialFetchGranules_to_fetchGranules (e.codeGrant i hi))
  have full : (fetch ()).run (stage c i) = .ok (.F_Base words[i]!) (stage c i) := by
    simp only [split.1, Bool.false_eq_true, if_false] at fetched
    change (fetch ()).run (stage c i) = .ok (.F_Base (BitVec.append (highHalf i) (lowHalf i))) (stage c i) at fetched
    rwa [split.2] at fetched
  have decoded := decode_linked (stage c i) ⟨i, by omega⟩ (e.landingDisabled i hi)
  have next : (effect c i (beforeEffect c i)).regs.get? .nextPC = some (retireDestination c i) := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [effect, beforeEffect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, addFour]
  exact retire_base _ _ _ _ _ (initialPC e i hi) full decoded (executeAt e i hi) next

private theorem chain {c : Call} {m : LinuxMapping} (e : SetupEntry c m) (n i : Nat)
    (bounds : i + n ≤ 11) :
    (Quic.Handle.RISCV64.retireSteps n).run (stage c i) = .ok true (stage c (i + n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have step := retired e i (by omega)
    unfold Quic.Handle.RISCV64.retireSteps
    simp only [run_bind, step, if_true]
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact ih (i + 1) (by omega)

theorem setup : SetupExpected := by
  intro c mapping e
  refine ⟨chain e 11 0 (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs, retireDestination, addFour, e.state]

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem executeLoad (s t : RAMMachine) (rs rd : regidx) (imm : BitVec 12) (data : Address)
    (read : (vmem_read rs (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s) (write : (wX_bits rd data).run s = .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits rd (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  simp only [run_bind, write, run_pure, RETIRE_SUCCESS]

private theorem executeFinish0 {c : Call} {nested : RAMMachine} {m : LinuxMapping}
    (e : FinishEntry c nested m) :
    (Quic.Handle.RISCV64.executeSite (instruction 11)).run (beforeFinishEffect c nested 0) =
      .ok (.Retire_Success ()) (finishEffect c 0 (beforeFinishEffect c nested 0)) := by
  let s := beforeFinishEffect c nested 0
  have raw : s.regs.get? .x2 = some (frame c) := by
    simp [s, beforeFinishEffect, finishStage, put, Std.ExtDHashMap.get?_insert, e.stack]
  have rd : (rX_bits (.Regidx 2)).run s = .ok (frame c) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw]
  have fit : (frame c).toNat = c.stack.toNat - 32 :=
    BitVec.toNat_sub_of_le (x := c.stack) (y := 32#64) e.limitStack
  have valid : (frame c + 24).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, fit]
    have := c.stack.isLt
    have := e.limitStack
    have := e.alignedStack
    change (c.stack.toNat - 32 + 24) % 2^64 % 8 = 0
    omega
  obtain ⟨bits, atStatus, mp⟩ := e.mstatus
  obtain ⟨mode, modeOk⟩ := e.translationMode
  have read := registerWordRead (.Regidx 2) rd e.linkUnmasked bits mode atStatus mp e.user modeOk
    e.linkRead valid
  rw [e.linkValue] at read
  exact executeLoad s _ (.Regidx 2) (.Regidx 1) 24 c.continuation read rfl

private theorem executeFinish1 {c : Call} {nested : RAMMachine} {m : LinuxMapping}
    (e : FinishEntry c nested m) :
    (Quic.Handle.RISCV64.executeSite (instruction 12)).run (beforeFinishEffect c nested 1) =
      .ok (.Retire_Success ()) (finishEffect c 1 (beforeFinishEffect c nested 1)) := by
  let s := beforeFinishEffect c nested 1
  have raw : s.regs.get? .x2 = some (frame c) := by
    simp [s, beforeFinishEffect, finishStage, finishEffect, put, Std.ExtDHashMap.get?_insert, e.stack]
  have rd : (rX_bits (.Regidx 2)).run s = .ok (frame c) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x2 _ raw]
  change (execute_ITYPE 32#12 (.Regidx 2) (.Regidx 2) .ADDI).run s = _
  apply add_immediate _ _ _ (frame c) rd
  have restore : frame c + (32#12).signExtend 64 = c.stack := by
    unfold frame
    rw [show (32#12).signExtend 64 = 32#64 by decide +kernel]
    bv_omega
  rw [restore]
  rfl

private theorem executeFinish2 {c : Call} {nested : RAMMachine} {m : LinuxMapping}
    (e : FinishEntry c nested m) :
    (Quic.Handle.RISCV64.executeSite (instruction 13)).run (beforeFinishEffect c nested 2) =
      .ok (.Retire_Success ()) (finishEffect c 2 (beforeFinishEffect c nested 2)) := by
  let s := beforeFinishEffect c nested 2
  have raw : s.regs.get? .x1 = some c.continuation := by
    simp [s, beforeFinishEffect, finishStage, finishEffect, put, Std.ExtDHashMap.get?_insert]
  have next : s.regs.get? .nextPC = some (site c 13 + 4#64) := by
    simp [s, beforeFinishEffect, put, Std.ExtDHashMap.get?_insert]
  exact run_link_return s c.continuation _ raw next e.returnAligned e.returnCompressedEnabled
    e.returnLandingDisabled

private theorem finishRetire {c : Call} {nested : RAMMachine} {m : LinuxMapping}
    (e : FinishEntry c nested m) (i : Nat) (hi : i < 3) :
    (retireFetched Quic.Handle.RISCV64.executeSite).run (finishStage c nested i) =
      .ok true (finishStage c nested (i + 1)) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have split : isRVC (lowHalf (11 + i)) = false ∧
      BitVec.append (highHalf (11 + i)) (lowHalf (11 + i)) = words[11 + i]! := by
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  have atPC : (finishStage c nested i).regs.get? .PC = some (site c (11 + i)) := by
    rcases cases with rfl | rfl | rfl
    · exact e.pc
    · simp [finishStage, finishDestination, put, Std.ExtDHashMap.get?_insert]
    · simp [finishStage, finishDestination, put, Std.ExtDHashMap.get?_insert]
  have fetched := fetch_from_mapping (site c (11 + i)) (lowHalf (11 + i)) (highHalf (11 + i)) atPC
    (e.codeAligned i hi) (e.compressedEnabled i hi) (initialFetchGranules_to_fetchGranules (e.codeGrant i hi))
  have full : (fetch ()).run (finishStage c nested i) = .ok (.F_Base words[11 + i]!) (finishStage c nested i) := by
    simp only [split.1, Bool.false_eq_true, if_false] at fetched
    change (fetch ()).run (finishStage c nested i) =
      .ok (.F_Base (BitVec.append (highHalf (11 + i)) (lowHalf (11 + i)))) (finishStage c nested i) at fetched
    rwa [split.2] at fetched
  have decoded := decode_linked (finishStage c nested i) ⟨11 + i, by omega⟩ (e.landingDisabled i hi)
  have next : (finishEffect c i (beforeFinishEffect c nested i)).regs.get? .nextPC =
      some (finishDestination c i) := by
    rcases cases with rfl | rfl | rfl <;>
      simp [finishEffect, beforeFinishEffect, finishDestination, put, Std.ExtDHashMap.get?_insert, addFour]
  have effect : (Quic.Handle.RISCV64.executeSite (instruction (11 + i))).run (beforeFinishEffect c nested i) =
      .ok (.Retire_Success ()) (finishEffect c i (beforeFinishEffect c nested i)) := by
    rcases cases with rfl | rfl | rfl
    · exact executeFinish0 e
    · exact executeFinish1 e
    · exact executeFinish2 e
  exact retire_base _ _ _ _ _ atPC full decoded effect next

private theorem finishChain {c : Call} {nested : RAMMachine} {m : LinuxMapping}
    (e : FinishEntry c nested m) (n i : Nat) (bounds : i + n ≤ 3) :
    (Quic.Handle.RISCV64.retireSteps n).run (finishStage c nested i) =
      .ok true (finishStage c nested (i + n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have step := finishRetire e i (by omega)
    unfold Quic.Handle.RISCV64.retireSteps
    simp only [run_bind, step, if_true]
    rw [show i + (n + 1) = i + 1 + n by omega]
    exact ih (i + 1) (by omega)

theorem finish : FinishExpected := by
  intro c nested mapping e
  refine ⟨finishChain e 3 0 (by decide), ?_, ?_, ?_, ?_, rfl, ?_⟩
  all_goals first
    | (solve | simp [finishStage, finishEffect, finishDestination, put, Std.ExtDHashMap.get?_insert, e.status])
    | intro r pc nx ra sp
      simp [finishStage, finishEffect, finishDestination, put, Std.ExtDHashMap.get?_insert,
        Ne.symm pc, Ne.symm nx, Ne.symm ra, Ne.symm sp]

theorem setup_observed {c : Call} {m : LinuxMapping} (e : SetupEntry c m) :
    observedSetup c = setupTrace c := by
  unfold observedSetup setupTrace
  apply List.map_congr_left
  intro i h
  have hi := List.mem_range.mp h
  have run := chain e i 0 (by omega)
  rw [Nat.zero_add] at run
  change (Quic.Handle.RISCV64.retireSteps i).run c.initial = .ok true (stage c i) at run
  simp only [Quic.Handle.RISCV64.observedReg, run, initialPC e i hi, Option.getD_some]
  by_cases h1 : i = 1
  · subst i
    simp [stage, effect, put, Std.ExtDHashMap.get?_insert]
  by_cases h3 : i = 3
  · subst i
    simp [stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs]
  by_cases h5 : i = 5
  · subst i
    simp [stage, effect, put, Std.ExtDHashMap.get?_insert, wordRegs]
  simp [h1, h3, h5]

theorem finish_observed {c : Call} {nested : RAMMachine} {m : LinuxMapping}
    (e : FinishEntry c nested m) : observedFinish c nested = finishTrace c := by
  unfold observedFinish finishTrace
  have run0 := finishChain e 0 0 (by decide)
  have run1 := finishChain e 1 0 (by decide)
  have run2 := finishChain e 2 0 (by decide)
  change (Quic.Handle.RISCV64.retireSteps 0).run nested = .ok true nested at run0
  change (Quic.Handle.RISCV64.retireSteps 1).run nested = .ok true (finishStage c nested 1) at run1
  change (Quic.Handle.RISCV64.retireSteps 2).run nested = .ok true (finishStage c nested 2) at run2
  have rng : List.range 3 = [0,1,2] := by decide
  simp [rng, Quic.Handle.RISCV64.observedReg, run0, run1, run2, e.stack, e.pc,
    finishStage, finishDestination, put, Std.ExtDHashMap.get?_insert]

end Quic.StreamHandle.RISCV64
