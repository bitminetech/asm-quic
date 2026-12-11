import Expected.QuicTPIntRISCV64WordCopy
import Expected.QuicTPIntRISCV64ByteCopy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeCopySelect (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_ANDI (imm,dst) => execute_C_ANDI imm dst
    | .C_BNEZ (imm,src) => execute_C_BNEZ imm src
    | .C_LI (imm,dst) => execute_C_LI imm dst
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.RTYPE (src2,src1,dst,.OR)) => execute_RTYPE src2 src1 dst .OR
  | .ExecuteAs (.ITYPE (imm,src,dst,.ANDI)) => execute_ITYPE imm src dst .ANDI
  | .ExecuteAs (.ITYPE (imm,src,dst,.ADDI)) => execute_ITYPE imm src dst .ADDI
  | .ExecuteAs (.BTYPE (imm,src2,src1,.BNE)) => execute_BTYPE imm src2 src1 .BNE
  | _ => pure (.Illegal_Instruction ())

def selectOffset (stage : Fin 4) (n : Nat) : Nat :=
  wordHead stage-10 + ([0,4,6,8,10] : List Nat)[n]!

def selectPC (base : Address) (stage : Fin 4) (n : Nat) : Address :=
  linkedAddress base (selectOffset stage n)

structure CopyPointers where
  dst : Address
  src : Address

def copyMask (p : CopyPointers) : Address := (p.dst ||| p.src) &&& 7

def selectBefore (s : RAMMachine) (base : Address) (stage : Fin 4) (n : Nat) : RAMMachine :=
  put s .nextPC (selectPC base stage (n+1))

def selectAfter (s : RAMMachine) (base : Address) (stage : Fin 4) (n : Nat) : RAMMachine :=
  put s .PC (selectPC base stage (n+1))

def selectState (s : RAMMachine) (base : Address) (stage : Fin 4) (p : CopyPointers) (n : Nat) : RAMMachine :=
  let a := selectAfter (put (selectBefore s base stage 0) .x13 (p.dst ||| p.src)) base stage 0
  let b := selectAfter (put (selectBefore a base stage 1) .x13 (copyMask p)) base stage 1
  let q := selectBefore b base stage 2
  let c := if copyMask p = 0 then selectAfter q base stage 2
    else put (put q .nextPC (bytePC base stage 0)) .PC (bytePC base stage 0)
  let d := selectAfter (put (selectBefore c base stage 3) .x14 8) base stage 3
  match n with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => d

structure CopySelectEntry (s : RAMMachine) (base : Address) (stage : Fin 4) (p : CopyPointers) : Prop where
  pc : s.regs.get? .PC = some (selectPC base stage 0)
  dst : s.regs.get? .x10 = some p.dst
  src : s.regs.get? .x11 = some p.src
  even : Sail.BitVec.access (bytePC base stage 0) 0 = 0#1
  branchZca : let q := selectBefore (selectState s base stage p 2) base stage 2
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∀ i : Fin 4, (i.val = 3 → copyMask p = 0) →
    let q := selectState s base stage p i.val
    let pc := selectPC base stage i.val
    let off := selectOffset stage i.val
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    ∃ mapping, InitialFetchGranules mapping q pc (halfword off) (halfword (off+2))

def CopySelectExpected : Prop :=
  ∀ s base stage p, CopySelectEntry s base stage p →
    let target := if copyMask p = 0 then wordPC base stage 0 else bytePC base stage 0
    let t := selectState s base stage p (if copyMask p = 0 then 4 else 3)
    (∀ (i : Fin 4), (i.val = 3 → copyMask p = 0) →
      (retireFetched executeCopySelect).run (selectState s base stage p i.val) =
        .ok true (selectState s base stage p (i.val+1))) ∧
    t.regs.get? .PC = some target ∧
    (copyMask p = 0 → t.regs.get? .x14 = some 8) ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x13 → r ≠ .x14 →
      t.regs.get? r = s.regs.get? r) ∧ t.mem = s.mem

end Quic.TPInt.RISCV64
