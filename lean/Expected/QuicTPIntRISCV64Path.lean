import Expected.QuicTPIntRISCV64Admission
import Expected.QuicSetLossTimerRFCPath

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002 (Prefix First)

/-- Select the generated Sail handlers by the linked text offset.
Every dispatched instruction is fetched and decoded in the current RAM. -/
inductive Block where
  | prologue | setup | bridge | writer | result | selectCopy | word | byte | capacity | publish | restore
  deriving DecidableEq

def Block.exec : Block → instruction → SailM ExecutionResult
  | .prologue => executePrologue
  | .setup => executeSetup
  | .bridge => executeWriterBridge
  | .writer => executeWriterSetup
  | .result => executeWriterResult
  | .selectCopy => executeCopySelect
  | .word => executeWordCopy
  | .byte => executeByteCopy
  | .capacity => executeCapacity
  | .publish => executePublish
  | .restore => executeRestore

def copyBlock (i : Nat) : Block :=
  if i < 10 then .selectCopy else if i < 26 then .word else .byte

def blockAt (i : Nat) : Block :=
  if i < 28 then .prologue else if i < 44 then .setup else if i < 48 then .prologue
  else if i < 52 then .bridge else if i < 272 then
    let k := (i-52)%74
    if k < 14 then .writer else if k < 18 then .prologue else if k < 28 then .result
    else if k < 72 then copyBlock (k-28) else .bridge
  else if i < 284 then .capacity else if i < 292 then .publish
  else if i < 336 then copyBlock (i-292) else if i < 338 then .publish else .restore

def Away (base ret : Address) : Prop :=
  368 ≤ (ret-base).toNat ∧ 48 ≤ (ret-callTarget base 0).toNat ∧ 82 ≤ (ret-callTarget base 1).toNat

def writerIndex (base link : Address) : Fin 3 :=
  if link = callResume base 1 then 0 else if link = callResume base 2 then 1 else 2

/-- Run a nested leaf as a single segment using its own fetched interpreter.
Reject any segment that has already fetched from the incoming continuation. -/
def advance (base : Address) (p : CallPlan) (s : RAMMachine) : Option RAMMachine :=
  let pc := (s.regs.get? .PC).getD 0
  let off := (pc-base).toNat
  if off < 368 then
    match (retireFetched (blockAt off).exec).run s with
    | .ok true t => some t
    | _ => none
  else if pc = callTarget base 0 then
    match (Quic.Vlen.RISCV64.run (Quic.Vlen.RISCV64.fuel p.width)).run s with
    | .ok (some pcs) t => if p.target ∈ pcs then none else some t
    | _ => none
  else if pc = callTarget base 1 then
    let k := writerIndex base ((s.regs.get? .x1).getD 0)
    match (Quic.Vput.RISCV64.run (Quic.Vput.RISCV64.fuel (p.stage k).leaf)).run s with
    | .ok (some tr) t => if Quic.Vput.RISCV64.Observation.fetch p.target ∈ tr then none else some t
    | _ => none
  else none

abbrev Until (base : Address) (p : CallPlan) :=
  Prefix (advance base p) (fun u => u.regs.get? .PC = some p.target)

def Returned (base : Address) (p : CallPlan) :=
  First (advance base p) (fun u => u.regs.get? .PC = some p.target)

end Quic.TPInt.RISCV64
