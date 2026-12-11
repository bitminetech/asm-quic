import Expected.QuicTPIntRISCV64Setup
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeWordCopy (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_LD (off,src,dst) => execute_C_LD off src dst
    | .C_SD (off,dst,src) => execute_C_SD off dst src
    | .C_J off => execute_C_J off
    | .C_ADDI (off,dst) => execute_C_ADDI off dst
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.BTYPE (off,src2,src1,.BLTU)) => execute_BTYPE off src2 src1 .BLTU
  | .ExecuteAs (.JAL (off,dst)) => execute_JAL off dst
  | .ExecuteAs (.LOAD (off,src,dst,false,8)) => execute_LOAD off src dst false 8
  | .ExecuteAs (.STORE (off,src,dst,8)) => execute_STORE off src dst 8
  | .ExecuteAs (.ITYPE (off,src,dst,.ADDI)) => execute_ITYPE off src dst .ADDI
  | _ => pure (.Illegal_Instruction ())

def wordHead (stage : Fin 4) : Nat := ([90,164,238,302] : List Nat)[stage.val]

def wordOffset (stage : Fin 4) (i : Nat) : Nat :=
  wordHead stage + ([0,4,6,8,10,12,14,16] : List Nat)[i]!

def wordPC (base : Address) (stage : Fin 4) (i : Nat) : Address :=
  linkedAddress base (wordOffset stage i)

def wordBefore (s : RAMMachine) (base : Address) (stage : Fin 4) (i : Nat) : RAMMachine :=
  put s .nextPC (wordPC base stage (i+1))

def wordFinish (s : RAMMachine) (base : Address) (stage : Fin 4) (i : Nat) : RAMMachine :=
  put s .PC (wordPC base stage (i+1))

structure WordCopyData where
  dst : Address
  src : Address
  count : Address
  physical : Address
  word : BitVec 64

def wordState (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordCopyData) (n : Nat) : RAMMachine :=
  let pre := fun q i => wordBefore q base stage i
  let aft := fun q i => wordFinish q base stage i
  let a := aft (pre s 0) 0
  let b := aft (put (pre a 1) .x15 v.word) 1
  let c := aft (Quic.RISCV64.WordRAM.patchWord (pre b 2) v.physical v.word) 2
  let d := aft (put (pre c 3) .x10 (v.dst+8)) 3
  let e := aft (put (pre d 4) .x11 (v.src+8)) 4
  let f := aft (put (pre e 5) .x12 (v.count-8)) 5
  let g := put (put (pre f 6) .nextPC (wordPC base stage 0)) .PC (wordPC base stage 0)
  match n with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | 6 => f
  | _ => g

structure WordCopyEntry (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordCopyData) : Prop where
  atHead : s.regs.get? .PC = some (wordPC base stage 0)
  countReg : s.regs.get? .x12 = some v.count
  srcReg : s.regs.get? .x11 = some v.src
  dstReg : s.regs.get? .x10 = some v.dst
  limitReg : s.regs.get? .x14 = some 8
  enough : 8 ≤ v.count.toNat
  dstAligned : v.dst.toNat % 8 = 0
  read : let q := wordBefore (wordState s base stage v 1) base stage 1
    (vmem_read (.Regidx 11) 0 8 (.Load .Data) false false false).run q = .ok (.Ok v.word) q
  write : Quic.RISCV64.WordRAM.OrdinaryWordWrite (wordBefore (wordState s base stage v 2) base stage 2) v.dst v.physical
  headAligned : Sail.BitVec.access (wordPC base stage 0) 0 = 0#1
  jumpZca : let q := wordBefore (wordState s base stage v 6) base stage 6
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∀ i : Fin 7, let q := wordState s base stage v i.val
    let pc := wordPC base stage i.val
    let off := wordOffset stage i.val
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    ∃ mapping, InitialFetchGranules mapping q pc (halfword off) (halfword (off+2))

def WordStepExpected : Prop :=
  ∀ s base (stage : Fin 4) v, WordCopyEntry s base stage v →
    let t := wordState s base stage v 7
    (∀ i : Fin 7, (retireFetched executeWordCopy).run (wordState s base stage v i.val) =
      .ok true (wordState s base stage v (i.val+1))) ∧
    t.regs.get? .PC = some (wordPC base stage 0) ∧
    t.regs.get? .x10 = some (v.dst+8) ∧ t.regs.get? .x11 = some (v.src+8) ∧
    t.regs.get? .x12 = some (v.count-8) ∧
    t.mem = (Quic.RISCV64.WordRAM.patchWord s v.physical v.word).mem ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x15 → t.regs.get? r = s.regs.get? r)

def wordExit (s : RAMMachine) (base : Address) (stage : Fin 4) : RAMMachine :=
  let target := wordPC base stage 7
  put (put (wordBefore s base stage 0) .nextPC target) .PC target

structure WordExitEntry (s : RAMMachine) (base : Address) (stage : Fin 4) (count : Address) : Prop where
  pc : s.regs.get? .PC = some (wordPC base stage 0)
  countReg : s.regs.get? .x12 = some count
  limit : s.regs.get? .x14 = some 8
  short : count.toNat < 8
  even : Sail.BitVec.access (wordPC base stage 0) 0 = 0#1
  targetEven : Sail.BitVec.access (wordPC base stage 7) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  jumpZca : let q := wordBefore s base stage 0
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∃ mapping, InitialFetchGranules mapping s (wordPC base stage 0)
    (halfword (wordOffset stage 0)) (halfword (wordOffset stage 0+2))

def WordExitExpected : Prop :=
  ∀ s base stage count, WordExitEntry s base stage count →
    (retireFetched executeWordCopy).run s = .ok true (wordExit s base stage)

end Quic.TPInt.RISCV64

