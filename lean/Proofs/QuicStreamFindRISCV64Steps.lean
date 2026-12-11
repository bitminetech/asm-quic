import Proofs.QuicStreamFindRISCV64Decode
import Proofs.RISCV64LinuxRAM

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v : Address) :
    mult_to_bits_half .Signed .Signed v (352 : Address) .Low = v * 352 := by
  change ((BitVec.ofInt 129 (v.toInt * (352 : Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem stride_index (s : RAMMachine) (index : Address)
    (cursor : (rX_bits (r 6)).run s = .ok index s)
    (stride : (rX_bits (r 7)).run s = .ok 352 s) :
    (execute_MUL (r 7) (r 6) (r 6) mulLow).run s =
      .ok (.Retire_Success ()) (put s .x6 (index * 352)) := by
  simp only [execute_MUL, run_bind, cursor, stride, mulLow, run_pure]
  erw [lowMul]
  rfl

theorem slot_offset (s : RAMMachine) (scaled table : Address)
    (cursor : (rX_bits (r 6)).run s = .ok scaled s)
    (tableReg : (rX_bits (r 5)).run s = .ok table s) :
    (execute_RTYPE (r 5) (r 6) (r 6) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x6 (scaled + table)) := by
  simp only [execute_RTYPE, run_bind, run_pure, cursor, tableReg]
  rfl

theorem slot_pointer (s : RAMMachine) (offset base : Address)
    (cursor : (rX_bits (r 6)).run s = .ok offset s)
    (baseReg : (rX_bits (r 10)).run s = .ok base s) :
    (execute_RTYPE (r 6) (r 10) (r 29) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x29 (base + offset)) := by
  simp only [execute_RTYPE, run_bind, run_pure, cursor, baseReg]
  rfl

theorem branch_equal (s : RAMMachine) (pc : Address) (imm : BitVec 13)
    (rs1 rs2 : BitVec 5) (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits (r rs1)).run s = .ok lhs s)
    (right : (rX_bits (r rs2)).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r rs2) (r rs1) .BEQ).run s =
      .ok (.Retire_Success ())
        (if lhs = rhs then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure]
  by_cases h : lhs = rhs <;> simp [h, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

theorem read_table (s : RAMMachine) (data : Address)
    (read : (vmem_read (r 10) 928 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 928 (r 10) (r 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

theorem read_head (s : RAMMachine) (data : Address)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 6) false 8).run s =
      .ok (.Retire_Success ()) (put s .x6 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

theorem read_query (s : RAMMachine) (data : Address)
    (read : (vmem_read (r 12) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 12) (r 12) false 8).run s =
      .ok (.Retire_Success ()) (put s .x12 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

theorem read_id (s : RAMMachine) (data : Address)
    (read : (vmem_read (r 29) 32 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 32 (r 29) (r 30) false 8).run s =
      .ok (.Retire_Success ()) (put s .x30 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

theorem read_next (s : RAMMachine) (data : Address)
    (read : (vmem_read (r 29) 24 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 24 (r 29) (r 6) false 8).run s =
      .ok (.Retire_Success ()) (put s .x6 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

theorem write_result (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 6)).run s = .ok data s)
    (write : (vmem_write (r 13) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 6) (r 13) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem direct_jump (s : RAMMachine) (pc next : Address) (displacement : BitVec 21)
    (atPC : s.regs.get? .PC = some pc)
    (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) displacement) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL displacement (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) displacement)) := by
  rw [execute_JAL]
  simp only [get_next_pc, run_bind, run_read s .PC pc atPC, run_read s .nextPC next atNext,
    permit_jump s _ aligned compressed]
  rfl

theorem jump_loop (s : RAMMachine) (pc next : Address)
    (atPC : s.regs.get? .PC = some pc)
    (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc - 26#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeSite (.C_J (-13))).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc - 26#64)) := by
  have sign : (sign_extend (m := 64) (2097126 : BitVec 21)) = 18446744073709551590#64 := by
    decide +kernel
  have offset : pc + 18446744073709551590#64 = pc - 26#64 := by
    rw [BitVec.sub_eq_add_neg]
    apply congrArg (pc + ·)
    decide +kernel
  have target : pc + sign_extend (m := 64) (2097126 : BitVec 21) = pc - 26#64 := by
    rw [sign, offset]
  have run := direct_jump s pc next 2097126 atPC atNext (target ▸ aligned) compressed
  rw [target] at run
  exact run

end Quic.StreamFind.RISCV64
