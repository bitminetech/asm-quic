import Models.QuicRingTidyRVPrefix
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- Use the pinned compressed expansions for both result stores and the return. -/
def executeSuffix (i : instruction) : SailM ExecutionResult :=
  let expanded := match i with
    | .C_SD (imm, base, source) => execute_C_SD imm base source
    | .C_LI (imm, dest) => execute_C_LI imm dest
    | .C_JR source => execute_C_JR source
    | _ => .Illegal_Instruction ()
  match expanded with
  | .ExecuteAs (.STORE (imm, src, base, width)) => execute_STORE imm src base width
  | .ExecuteAs (.ITYPE (imm, source, dest, op)) => execute_ITYPE imm source dest op
  | .ExecuteAs (.JALR (imm, source, dest)) => execute_JALR imm source dest
  | _ => pure (.Illegal_Instruction ())

def storesAndReturn : SailM Bool := do
  let head ← retireFetched executeSuffix
  if !head then pure false else
    let count ← retireFetched executeSuffix
    if !count then pure false else
      let status ← retireFetched executeSuffix
      if !status then pure false else retireFetched executeSuffix

structure SuffixFetchGrant (mapping : LinuxMapping) (s : RAMMachine)
    (pc : Address) (half high : BitVec 16) : Prop where
  atPC : s.regs.get? .PC = some pc
  executable : InitialFetchGranules mapping s pc half high
  aligned : Sail.BitVec.access pc 0 = 0#1
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s

structure SuffixStoreGrant (mapping : LinuxMapping) (s : RAMMachine)
    (pc metadata off physical value : Address) (reg : regidx) (half high : BitVec 16) : Prop where
  code : SuffixFetchGrant mapping s pc half high
  source : (rX_bits reg).run (prefixStage s pc) = .ok value (prefixStage s pc)
  pointer : (rX_bits (r 10)).run (prefixStage s pc) = .ok metadata (prefixStage s pc)
  aligned : (metadata + off).toNat % 8 = 0
  writable : OrdinaryWordWrite (prefixStage s pc) (metadata + off) physical

def suffixStore (s : RAMMachine) (pc physical value : Address) : RAMMachine :=
  put (patchWord (prefixStage s pc) physical value) .PC (pc + 2)

def suffixStatus (s : RAMMachine) (pc : Address) : RAMMachine := prefixNext s pc .x10 0

def suffixReturn (s : RAMMachine) (pc target : Address) : RAMMachine :=
  put (put (prefixStage s pc) .nextPC target) .PC target

structure SuffixReturnGrant (mapping : LinuxMapping) (s : RAMMachine)
    (pc target : Address) : Prop where
  code : SuffixFetchGrant mapping s pc 0x8082 0x0013
  link : s.regs.get? .x1 = some target
  targetAligned : Sail.BitVec.access target 0 = 0#1
  compressed : (currentlyEnabled .Ext_Zca).run (prefixStage s pc) = .ok true (prefixStage s pc)
  noLanding :
    (currentlyEnabled .Ext_Zicfilp).run (prefixStage s pc) = .ok false (prefixStage s pc)

end Quic.RingTidy.RISCV64
