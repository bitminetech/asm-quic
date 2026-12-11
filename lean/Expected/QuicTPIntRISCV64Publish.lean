import Expected.QuicTPIntRISCV64Capacity
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def executePublish (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_LI (imm,dst) => execute_C_LI imm dst
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.STORE (off,src,dst,8)) => execute_STORE off src dst 8
  | .ExecuteAs (.ITYPE (off,src,dst,.ADDI)) => execute_ITYPE off src dst .ADDI
  | _ => pure (.Illegal_Instruction ())

structure PublishFetch (s : RAMMachine) (base : Address) (off : Nat) : Prop where
  pc : s.regs.get? .PC = some (linkedAddress base off)
  even : Sail.BitVec.access (linkedAddress base off) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  image : ∃ m, InitialFetchGranules m s (linkedAddress base off) (halfword off) (halfword (off+2))

def publishedHeader (s : RAMMachine) (base physical size : Address) : RAMMachine :=
  let next := linkedAddress base 288
  put (patchWord (put s .nextPC next) physical size) .PC next

def publishDestination (s : RAMMachine) (base output : Address) : RAMMachine :=
  let next := linkedAddress base 292
  put (put (put s .nextPC next) .x10 (output+8)) .PC next

structure PublishEntry (s : RAMMachine) (base output physical size : Address) : Prop where
  hdr : PublishFetch s base 284
  arg : PublishFetch (publishedHeader s base physical size) base 288
  outputReg : s.regs.get? .x20 = some output
  sizeReg : s.regs.get? .x12 = some size
  aligned : output.toNat % 8 = 0
  write : OrdinaryWordWrite (put s .nextPC (linkedAddress base 288)) output physical

def PublishExpected : Prop :=
  ∀ s base output physical size, PublishEntry s base output physical size →
    let q := publishedHeader s base physical size
    let t := publishDestination q base output
    (retireFetched executePublish).run s = .ok true q ∧
    (retireFetched executePublish).run q = .ok true t ∧
    t.regs.get? .PC = some (linkedAddress base 292) ∧
    t.regs.get? .x10 = some (output+8) ∧
    t.mem = (patchWord s physical size).mem ∧
    ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → t.regs.get? r = s.regs.get? r

def successStatus (s : RAMMachine) (base : Address) : RAMMachine :=
  let next := linkedAddress base 338
  put (put (put s .nextPC next) .x10 0) .PC next

def SuccessStatusExpected : Prop :=
  ∀ s base, PublishFetch s base 336 →
    let t := successStatus s base
    (retireFetched executePublish).run s = .ok true t ∧
    t.regs.get? .PC = some (linkedAddress base 338) ∧
    t.regs.get? .x10 = some 0 ∧ t.mem = s.mem ∧
    ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → t.regs.get? r = s.regs.get? r

end Quic.TPInt.RISCV64
