import Expected.QuicTPIntRISCV64Setup

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeCapacity (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_ADDI4SPN (dst,off) => execute_C_ADDI4SPN dst off
    | .C_LI (imm,dst) => execute_C_LI imm dst
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.RTYPE (src2,src1,dst,.SUB)) => execute_RTYPE src2 src1 dst .SUB
  | .ExecuteAs (.ITYPE (imm,src,dst,.ADDI)) => execute_ITYPE imm src dst .ADDI
  | .ExecuteAs (.BTYPE (imm,src2,src1,.BLTU)) => execute_BTYPE imm src2 src1 .BLTU
  | _ => pure (.Illegal_Instruction ())

def capacityOffset (n : Nat) : Nat := ([272,274,278,280,284] : List Nat)[n]!
def capacityPC (base : Address) (n : Nat) : Address := linkedAddress base (capacityOffset n)

structure CapacityData where
  sp : Address
  cursor : Address
  available : Address

def wireSize (v : CapacityData) : Address := v.cursor-(v.sp+112)

def capacityTarget (base : Address) (v : CapacityData) : Address :=
  if v.available.toNat < (wireSize v).toNat then linkedAddress base 338 else capacityPC base 4

def capacityBefore (s : RAMMachine) (base : Address) (n : Nat) : RAMMachine :=
  put s .nextPC (capacityPC base (n+1))

def capacityFallthrough (s : RAMMachine) (base : Address) (n : Nat) : RAMMachine :=
  put s .PC (capacityPC base (n+1))

def capacityState (s : RAMMachine) (base : Address) (v : CapacityData) (n : Nat) : RAMMachine :=
  let a := capacityFallthrough (put (capacityBefore s base 0) .x11 (v.sp+112)) base 0
  let b := capacityFallthrough (put (capacityBefore a base 1) .x12 (wireSize v)) base 1
  let c := capacityFallthrough (put (capacityBefore b base 2) .x10 1) base 2
  let branched := if v.available.toNat < (wireSize v).toNat then
      put (capacityBefore c base 3) .nextPC (capacityTarget base v)
    else capacityBefore c base 3
  match n with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => c
  | _ => put branched .PC (capacityTarget base v)

structure CapacityEntry (s : RAMMachine) (base : Address) (v : CapacityData) : Prop where
  pc : s.regs.get? .PC = some (capacityPC base 0)
  sp : s.regs.get? .x2 = some v.sp
  cursor : s.regs.get? .x10 = some v.cursor
  available : s.regs.get? .x19 = some v.available
  targetEven : Sail.BitVec.access (capacityTarget base v) 0 = 0#1
  branchZca : let q := capacityBefore (capacityState s base v 3) base 3
    (currentlyEnabled .Ext_Zca).run q = .ok true q
  fetch : ∀ i : Fin 4, let q := capacityState s base v i.val
    let pc := capacityPC base i.val
    let off := capacityOffset i.val
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    ∃ mapping, InitialFetchGranules mapping q pc (halfword off) (halfword (off+2))

def CapacityExpected : Prop :=
  ∀ s base v, CapacityEntry s base v →
    let t := capacityState s base v 4
    (∀ i : Fin 4, (retireFetched executeCapacity).run (capacityState s base v i.val) =
      .ok true (capacityState s base v (i.val+1))) ∧
    t.regs.get? .PC = some (capacityTarget base v) ∧
    t.regs.get? .x12 = some (wireSize v) ∧ t.regs.get? .x11 = some (v.sp+112) ∧
    t.regs.get? .x10 = some 1 ∧ t.mem = s.mem ∧
    ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      t.regs.get? r = s.regs.get? r

end Quic.TPInt.RISCV64
