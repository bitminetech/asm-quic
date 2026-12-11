import Expected.QuicTPIntRISCV64Prologue
import Expected.QuicTPIntRISCV64LinkedFetch

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeSetup (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_LD (off,src,dst) => execute_C_LD off src dst
    | .C_MV (dst,src) => execute_C_MV dst src
    | .C_ADDI4SPN (dst,off) => execute_C_ADDI4SPN dst off
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.LOAD (off,src,dst,false,8)) => execute_LOAD off src dst false 8
  | .ExecuteAs (.RTYPE (src,zero,dst,.ADD)) => execute_RTYPE src zero dst .ADD
  | .ExecuteAs (.ITYPE (off,src,dst,.ADDI)) => execute_ITYPE off src dst .ADDI
  | _ => pure (.Illegal_Instruction ())

structure SetupData where
  id : Address
  value : Address
  capacity : Address
  output : Address
  valuePointer : Address
  frame : Address

def setupPC (base : Address) (n : Nat) : Address :=
  linkedAddress base (([28,32,34,38,40,42,44] : List Nat)[n]!)

def setupBefore (s : RAMMachine) (base : Address) (n : Nat) : RAMMachine :=
  put s .nextPC (setupPC base (n+1))

def setupFinish (s : RAMMachine) (base : Address) (n : Nat) : RAMMachine :=
  put s .PC (setupPC base (n+1))

def setupState (s : RAMMachine) (base : Address) (v : SetupData) (i : Nat) : RAMMachine :=
  let a := setupFinish (put (setupBefore s base 0) .x18 v.id) base 0
  let b := setupFinish (put (setupBefore a base 1) .x9 v.value) base 1
  let c := setupFinish (put (setupBefore b base 2) .x19 v.capacity) base 2
  let d := setupFinish (put (setupBefore c base 3) .x20 v.output) base 3
  let e := setupFinish (put (setupBefore d base 4) .x10 v.valuePointer) base 4
  let f := setupFinish (put (setupBefore e base 5) .x11 (v.frame+136)) base 5
  match i with
  | 0 => s
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | _ => f

structure SetupEntry (s : RAMMachine) (base : Address) (v : SetupData) : Prop where
  pc : s.regs.get? .PC = some (setupPC base 0)
  stack : s.regs.get? .x2 = some v.frame
  output : s.regs.get? .x13 = some v.output
  valuePointer : s.regs.get? .x11 = some v.valuePointer
  idLoad : let q := setupBefore s base 0
    (vmem_read (.Regidx 10) 0 8 (.Load .Data) false false false).run q = .ok (.Ok v.id) q
  valueLoad : let q := setupBefore (setupState s base v 1) base 1
    (vmem_read (.Regidx 11) 0 8 (.Load .Data) false false false).run q = .ok (.Ok v.value) q
  capacityLoad : let q := setupBefore (setupState s base v 2) base 2
    (vmem_read (.Regidx 12) 0 8 (.Load .Data) false false false).run q = .ok (.Ok v.capacity) q
  fetch : ∀ i : Fin 6, let q := setupState s base v i.val
    let pc := setupPC base i.val
    let off := ([28,32,34,38,40,42] : List Nat)[i.val]
    Sail.BitVec.access pc 0 = 0#1 ∧
    (currentlyEnabled .Ext_Zca).run q = .ok true q ∧
    (currentlyEnabled .Ext_Zicfilp).run q = .ok false q ∧
    ∃ mapping, InitialFetchGranules mapping q pc (halfword off) (halfword (off+2))

def SetupExpected : Prop :=
  ∀ s base data, SetupEntry s base data →
    (∀ i : Fin 6, (retireFetched executeSetup).run (setupState s base data i.val) =
      .ok true (setupState s base data (i.val+1))) ∧
    let t := setupState s base data 6
    t.mem = s.mem ∧ t.regs.get? .PC = some (linkedAddress base 44) ∧
    t.regs.get? .x2 = some data.frame ∧ t.regs.get? .x18 = some data.id ∧
    t.regs.get? .x9 = some data.value ∧ t.regs.get? .x19 = some data.capacity ∧
    t.regs.get? .x20 = some data.output ∧ t.regs.get? .x10 = some data.valuePointer ∧
    t.regs.get? .x11 = some (data.frame+136)

end Quic.TPInt.RISCV64
