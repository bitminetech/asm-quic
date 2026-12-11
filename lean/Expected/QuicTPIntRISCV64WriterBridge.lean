import Expected.QuicTPIntRISCV64WriterSetup

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def executeWriterBridge (inst : instruction) : SailM ExecutionResult :=
  match inst with
  | .C_LDSP (off,dst) => match execute_C_LDSP off dst with
    | .ExecuteAs (.LOAD (imm,src,dst,false,8)) => execute_LOAD imm src dst false 8
    | _ => pure (.Illegal_Instruction ())
  | _ => executeSetup inst

def bridgeOffset (stage : Fin 3) : Nat := ([48,124,198] : List Nat)[stage.val]

def bridgePC (base : Address) (stage : Fin 3) : Address := linkedAddress base (bridgeOffset stage)

def firstBridge (s : RAMMachine) (base v : Address) : RAMMachine :=
  put (put (put s .nextPC (linkedAddress base 50)) .x11 v) .PC (linkedAddress base 50)

def bridgeFinish (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData) : RAMMachine :=
  let pc := writerPC base stage 0
  if stage = 0 then
    put (put (put (firstBridge s base v.value) .nextPC pc) .x10 (v.sp+112)) .PC pc
  else put (put (put s .nextPC pc) .x11 v.value) .PC pc

structure BridgeFetch (s : RAMMachine) (pc : Address) (off : Nat) : Prop where
  atPC : s.regs.get? .PC = some pc
  aligned : Sail.BitVec.access pc 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run s = .ok true s
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  granules : ∃ mapping, InitialFetchGranules mapping s pc (halfword off) (halfword (off+2))

structure WriterBridgeEntry (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData) : Prop where
  fetch : BridgeFetch s (bridgePC base stage) (bridgeOffset stage)
  sp : s.regs.get? .x2 = some v.sp
  firstValue : stage = 0 → s.regs.get? .x18 = some v.value
  firstCursor : stage = 0 → v.cursor = v.sp+112
  firstTail : stage = 0 → BridgeFetch (firstBridge s base v.value) (linkedAddress base 50) 50
  lengthValue : stage=1 →
    let q := put s .nextPC (writerPC base stage 0)
    (vmem_read (.Regidx 2) 136 8 (.Load .Data) false false false).run q = .ok (.Ok v.value) q
  lastValue : stage = 2 → s.regs.get? .x9 = some v.value
  nextCursor : stage ≠ 0 → s.regs.get? .x10 = some v.cursor

def WriterBridgeExpected : Prop :=
  ∀ s base (stage : Fin 3) v, WriterBridgeEntry s base stage v →
    let t := bridgeFinish s base stage v
    (if stage = 0 then
       (retireFetched executeWriterBridge).run s = .ok true (firstBridge s base v.value) ∧
       (retireFetched executeWriterBridge).run (firstBridge s base v.value) = .ok true t
     else (retireFetched executeWriterBridge).run s = .ok true t) ∧
    t.mem = s.mem ∧ t.regs.get? .PC = some (writerPC base stage 0) ∧
    t.regs.get? .x2 = some v.sp ∧ t.regs.get? .x11 = some v.value ∧ t.regs.get? .x10 = some v.cursor ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 →
      t.regs.get? r = s.regs.get? r)

end Quic.TPInt.RISCV64
