import Expected.QuicTPIntRISCV64CopySelect
import Expected.QuicTPIntRISCV64Publish

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeWriterResult (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_BEQZ (imm,src) => execute_C_BEQZ imm src
    | .C_LDSP (imm,dst) => execute_C_LDSP imm dst
    | .C_ADDI4SPN (dst,imm) => execute_C_ADDI4SPN dst imm
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.BTYPE (off,src2,src1,.BEQ)) => execute_BTYPE off src2 src1 .BEQ
  | .ExecuteAs (.LOAD (off,src,dst,false,8)) => execute_LOAD off src dst false 8
  | .ExecuteAs (.ITYPE (off,src,dst,.ADDI)) => execute_ITYPE off src dst .ADDI
  | _ => pure (.Illegal_Instruction ())

def writerResultOffset (stage : Fin 3) (i : Nat) : Nat :=
  70+74*stage.val + ([0,4,6,8,10] : List Nat)[i]!

def writerResultPC (base : Address) (stage : Fin 3) (i : Nat) : Address :=
  linkedAddress base (writerResultOffset stage i)

def writerResultStage (stage : Fin 3) : Fin 4 := ⟨stage.val, Nat.lt_trans stage.isLt (by decide)⟩

structure WriterResultData where
  sp : Address
  cursor : Address
  size : Address

def writerResultBefore (s : RAMMachine) (base : Address) (stage : Fin 3) (i : Nat) : RAMMachine :=
  put s .nextPC (writerResultPC base stage (i+1))

def writerResultState (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterResultData) (i : Nat) : RAMMachine :=
  let pc := writerResultPC base stage
  let a := put (put (put s .nextPC (pc 0+2)) .nextPC (pc 1)) .PC (pc 1)
  let b := put (put (writerResultBefore a base stage 1) .x10 v.cursor) .PC (pc 2)
  let c := put (put (writerResultBefore b base stage 2) .x11 (v.sp+168)) .PC (pc 3)
  let d := put (put (writerResultBefore c base stage 3) .x12 v.size) .PC (pc 4)
  match i with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => d

structure WriterResultEntry (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterResultData) : Prop where
  status : s.regs.get? .x10 = some 0
  sp : s.regs.get? .x2 = some v.sp
  targetEven : Sail.BitVec.access (writerResultPC base stage 1) 0 = 0#1
  branchZca : let q := put s .nextPC (writerResultPC base stage 0+2)
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∀ i : Fin 4, PublishFetch (writerResultState s base stage v i.val) base (writerResultOffset stage i.val)
  readCursor : let q := writerResultBefore (writerResultState s base stage v 1) base stage 1
    (vmem_read (.Regidx 2) 176 8 (.Load .Data) false false false).run q = .ok (.Ok v.cursor) q
  readSize : let q := writerResultBefore (writerResultState s base stage v 3) base stage 3
    (vmem_read (.Regidx 2) 160 8 (.Load .Data) false false false).run q = .ok (.Ok v.size) q

def WriterResultExpected : Prop :=
  ∀ s base stage v, WriterResultEntry s base stage v →
    let t := writerResultState s base stage v 4
    (∀ i : Fin 4, (retireFetched executeWriterResult).run (writerResultState s base stage v i.val) =
      .ok true (writerResultState s base stage v (i.val+1))) ∧
    t.regs.get? .PC = some (selectPC base (writerResultStage stage) 0) ∧
    t.regs.get? .x10 = some v.cursor ∧ t.regs.get? .x11 = some (v.sp+168) ∧
    t.regs.get? .x12 = some v.size ∧ t.mem = s.mem ∧
    ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      t.regs.get? r = s.regs.get? r

end Quic.TPInt.RISCV64
