import Expected.QuicTPIntRISCV64Setup
import Expected.QuicTPIntRISCV64Jumps

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def executeWriterSetup (inst : instruction) : SailM ExecutionResult :=
  match inst with
  | .C_LI (imm,dst) => match execute_C_LI imm dst with
    | .ExecuteAs (.ITYPE (offset,src,dst,.ADDI)) => execute_ITYPE offset src dst .ADDI
    | _ => pure (.Illegal_Instruction ())
  | .C_ADDI4SPN _ => executeSetup inst
  | _ => executePrologue inst

def writerOffset (stage : Fin 3) : Nat := 52+74*stage.val

def writerPC (base : Address) (stage : Fin 3) (n : Nat) : Address :=
  linkedAddress base (writerOffset stage+2*n)

def writerBefore (s : RAMMachine) (base : Address) (stage : Fin 3) (n : Nat) : RAMMachine :=
  put s .nextPC (writerPC base stage (n+1))

def writerFinish (s : RAMMachine) (base : Address) (stage : Fin 3) (n : Nat) : RAMMachine :=
  put s .PC (writerPC base stage (n+1))

structure WriterSetupData where
  sp : Address
  value : Address
  cursor : Address
  valuePhysical : Address
  capacityPhysical : Address
  cursorPhysical : Address

def writerState (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData) (n : Nat) : RAMMachine :=
  let pre := fun q i => writerBefore q base stage i
  let aft := fun q i => writerFinish q base stage i
  let a := aft (patchWord (pre s 0) v.valuePhysical v.value) 0
  let b := aft (put (pre a 1) .x12 8) 1
  let c := aft (patchWord (pre b 2) v.capacityPhysical 8) 2
  let d := aft (patchWord (pre c 3) v.cursorPhysical v.cursor) 3
  let e := aft (put (pre d 4) .x10 (v.sp+144)) 4
  let f := aft (put (pre e 5) .x11 (v.sp+152)) 5
  let g := aft (put (pre f 6) .x12 (v.sp+160)) 6
  match n with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | 6 => f
  | _ => g

structure WriterSetupEntry (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData) : Prop where
  atStart : s.regs.get? .PC = some (writerPC base stage 0)
  sp : s.regs.get? .x2 = some v.sp
  val : s.regs.get? .x11 = some v.value
  dst : s.regs.get? .x10 = some v.cursor
  alignment : v.sp.toNat % 8 = 0
  valWrite : OrdinaryWordWrite (writerBefore s base stage 0) (v.sp+144) v.valuePhysical
  capWrite : OrdinaryWordWrite (writerBefore (writerState s base stage v 2) base stage 2) (v.sp+152) v.capacityPhysical
  dstWrite : OrdinaryWordWrite (writerBefore (writerState s base stage v 3) base stage 3) (v.sp+176) v.cursorPhysical
  fetch : ∀ i : Fin 7, let q := writerState s base stage v i.val
    let off : Nat := writerOffset stage + 2 * (Fin.val i)
    let pc := writerPC base stage i.val
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    ∃ mapping, InitialFetchGranules mapping q pc (halfword off) (halfword (off+2))

def WriterSetupExpected : Prop :=
  ∀ s base (stage : Fin 3) v, WriterSetupEntry s base stage v →
    let t := writerState s base stage v 7
    (∀ i : Fin 7, (retireFetched executeWriterSetup).run (writerState s base stage v i.val) =
      .ok true (writerState s base stage v (i.val+1))) ∧
    t.regs.get? .PC = some (callPC base ⟨stage.val+1,by have := stage.isLt; omega⟩) ∧
    t.regs.get? .x10 = some (v.sp+144) ∧ t.regs.get? .x11 = some (v.sp+152) ∧
    t.regs.get? .x12 = some (v.sp+160) ∧ t.regs.get? .x2 = some v.sp ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      t.regs.get? r = s.regs.get? r) ∧
    t.mem = (patchWord (patchWord (patchWord s v.valuePhysical v.value)
      v.capacityPhysical 8) v.cursorPhysical v.cursor).mem

end Quic.TPInt.RISCV64
