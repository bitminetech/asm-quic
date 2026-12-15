import Proofs.QuicDropSpaceRecordsRISCV64Step

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Quic.CloseTimer.RISCV64 (add_immediate jump_link run_store_word)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem loadAt (h : Grants g) (f : Frame g m) {x : Address} (imm : BitVec 12)
    (src dst : regidx) (read : (rX_bits src).run m = .ok x m)
    (ok : readable g (x + imm.signExtend 64) 8) (aligned : (x + imm.signExtend 64).toNat % 8 = 0)
    (write : (wX_bits dst (g.word m (x + imm.signExtend 64))).run m = .ok () t) :
    (execute_LOAD imm src dst false 8).run m = .ok (.Retire_Success ()) t := by
  have data := safeLoad h f src read ok aligned
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run m = .ok () m := rfl
  simp only [execute_LOAD,run_bind,width,show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [data]
  simp only [run_bind]
  erw [show extend_value false (g.word m (x + imm.signExtend 64)) =
    g.word m (x + imm.signExtend 64) from BitVec.signExtend_eq _,write]
  rfl

theorem aluAnd {a b : Address} (i j k : regidx)
    (l : (rX_bits i).run m = .ok a m) (r : (rX_bits j).run m = .ok b m)
    (w : (wX_bits k (a &&& b)).run m = .ok () t) :
    (execute_RTYPE j i k .AND).run m = .ok (.Retire_Success ()) t := by
  simp only [execute_RTYPE,run_bind,run_pure,l,r]
  erw [w]
  rfl


end Quic.DropSpaceRecords.RISCV64
