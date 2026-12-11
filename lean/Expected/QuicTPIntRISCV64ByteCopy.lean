import Expected.QuicTPIntRISCV64Setup

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeByteCopy (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_BEQZ (off,src) => execute_C_BEQZ off src
    | .C_J off => execute_C_J off
    | .C_ADDI (off,dst) => execute_C_ADDI off dst
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.BTYPE (off,src2,src1,.BEQ)) => execute_BTYPE off src2 src1 .BEQ
  | .ExecuteAs (.JAL (off,dst)) => execute_JAL off dst
  | .ExecuteAs (.LOAD (off,src,dst,true,1)) => execute_LOAD off src dst true 1
  | .ExecuteAs (.STORE (off,src,dst,1)) => execute_STORE off src dst 1
  | .ExecuteAs (.ITYPE (off,src,dst,.ADDI)) => execute_ITYPE off src dst .ADDI
  | _ => pure (.Illegal_Instruction ())

def byteHead (stage : Fin 4) : Nat := ([106,180,254,318] : List Nat)[stage.val]

def byteOffset (stage : Fin 4) (i : Nat) : Nat :=
  byteHead stage + ([0,2,6,10,12,14,16,18] : List Nat)[i]!

def bytePC (base : Address) (stage : Fin 4) (i : Nat) : Address :=
  linkedAddress base (byteOffset stage i)

def byteBefore (s : RAMMachine) (base : Address) (stage : Fin 4) (i : Nat) : RAMMachine :=
  put s .nextPC (bytePC base stage (i+1))

def byteFinish (s : RAMMachine) (base : Address) (stage : Fin 4) (i : Nat) : RAMMachine :=
  put s .PC (bytePC base stage (i+1))

structure ByteCopyData where
  dst : Address
  src : Address
  count : Address
  physical : Address
  byte : BitVec 8

def byteState (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteCopyData) (n : Nat) : RAMMachine :=
  let pre := fun q i => byteBefore q base stage i
  let aft := fun q i => byteFinish q base stage i
  let a := aft (pre s 0) 0
  let b := aft (put (pre a 1) .x15 (v.byte.zeroExtend 64)) 1
  let c := aft (patchRAM (pre b 2) v.physical v.byte) 2
  let d := aft (put (pre c 3) .x10 (v.dst+1)) 3
  let e := aft (put (pre d 4) .x11 (v.src+1)) 4
  let f := aft (put (pre e 5) .x12 (v.count-1)) 5
  let g := put (put (pre f 6) .nextPC (bytePC base stage 0)) .PC (bytePC base stage 0)
  match n with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | 6 => f
  | _ => g

structure ByteCopyEntry (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteCopyData) : Prop where
  atHead : s.regs.get? .PC = some (bytePC base stage 0)
  countReg : s.regs.get? .x12 = some v.count
  srcReg : s.regs.get? .x11 = some v.src
  dstReg : s.regs.get? .x10 = some v.dst
  nonzero : v.count ≠ 0
  read : let q := byteBefore (byteState s base stage v 1) base stage 1
    (vmem_read (.Regidx 11) 0 1 (.Load .Data) false false false).run q = .ok (.Ok v.byte) q
  write : OrdinaryByteWrite (byteBefore (byteState s base stage v 2) base stage 2) v.dst v.physical
  headAligned : Sail.BitVec.access (bytePC base stage 0) 0 = 0#1
  jumpZca : let q := byteBefore (byteState s base stage v 6) base stage 6
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∀ i : Fin 7, let q := byteState s base stage v i.val
    let pc := bytePC base stage i.val
    let off := byteOffset stage i.val
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    ∃ mapping, InitialFetchGranules mapping q pc (halfword off) (halfword (off+2))

def ByteStepExpected : Prop :=
  ∀ s base (stage : Fin 4) v, ByteCopyEntry s base stage v →
    let t := byteState s base stage v 7
    (∀ i : Fin 7, (retireFetched executeByteCopy).run (byteState s base stage v i.val) =
      .ok true (byteState s base stage v (i.val+1))) ∧
    t.regs.get? .PC = some (bytePC base stage 0) ∧
    t.regs.get? .x10 = some (v.dst+1) ∧ t.regs.get? .x11 = some (v.src+1) ∧
    t.regs.get? .x12 = some (v.count-1) ∧
    t.mem = (patchRAM s v.physical v.byte).mem ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x15 → t.regs.get? r = s.regs.get? r)

def byteExit (s : RAMMachine) (base : Address) (stage : Fin 4) : RAMMachine :=
  let target := bytePC base stage 7
  put (put (byteBefore s base stage 0) .nextPC target) .PC target

structure ByteExitEntry (s : RAMMachine) (base : Address) (stage : Fin 4) : Prop where
  pc : s.regs.get? .PC = some (bytePC base stage 0)
  count : s.regs.get? .x12 = some 0
  even : Sail.BitVec.access (bytePC base stage 0) 0 = 0#1
  targetEven : Sail.BitVec.access (bytePC base stage 7) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  jumpZca : let q := byteBefore s base stage 0
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∃ mapping, InitialFetchGranules mapping s (bytePC base stage 0)
    (halfword (byteOffset stage 0)) (halfword (byteOffset stage 0+2))

def ByteExitExpected : Prop :=
  ∀ s base stage, ByteExitEntry s base stage →
    (retireFetched executeByteCopy).run s = .ok true (byteExit s base stage)

end Quic.TPInt.RISCV64
