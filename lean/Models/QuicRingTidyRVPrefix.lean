import Models.QuicRingTidyRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Follow the pinned compressed load expansion into its base instruction. -/
def executePrefix : instruction → SailM ExecutionResult
  | .C_LD (imm, source, dest) =>
    match execute_C_LD imm source dest with
    | .ExecuteAs (.LOAD (offset, base, reg, unsigned, width)) =>
      execute_LOAD offset base reg unsigned width
    | _ => pure (.Illegal_Instruction ())
  | _ => pure (.Illegal_Instruction ())

def prefixStage (s : RAMMachine) (pc : Address) : RAMMachine := put s .nextPC (pc + 2)

def prefixNext (s : RAMMachine) (pc : Address) (dest : Register)
    (v : RegisterType dest) : RAMMachine :=
  put (put (prefixStage s pc) dest v) .PC (pc + 2)

structure PrefixLoadGrant (mapping : LinuxMapping) (s : RAMMachine) (pc metadata off : Address)
    (half high : BitVec 16) : Prop where
  atPC : s.regs.get? .PC = some pc
  executable : FetchGranules mapping s pc half high
  pcAligned : Sail.BitVec.access pc 0 = 0#1
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  source : (rX_bits (r 10)).run (prefixStage s pc) = .ok metadata (prefixStage s pc)
  unmasked :
    (transform_effective_address (.Virtaddr (metadata + off)) (.Load .Data)).run (prefixStage s pc) =
      .ok (.Virtaddr (metadata + off)) (prefixStage s pc)
  mstatus : ∃ status : Address, (prefixStage s pc).regs.get? .mstatus = some status ∧
    _get_Mstatus_MPRV status = 0#1
  user : (prefixStage s pc).regs.get? .cur_privilege = some .User
  mode : ∃ mode : SATPMode, (translationMode .User).run (prefixStage s pc) = .ok mode (prefixStage s pc)
  readable : OrdinaryRead mapping (prefixStage s pc) (metadata + off) 8 (.Load .Data)
  dataAligned : (metadata + off).toNat % 8 = 0

def PrefixState (mapping : LinuxMapping) (s : RAMMachine) (pc metadata : Address) : RAMMachine :=
  let s0 := prefixNext s pc .x12 (mappedBytes mapping (metadata + 0) 8)
  let s1 := prefixNext s0 (pc + 2) .x13 (mappedBytes mapping (metadata + 8) 8)
  prefixNext s1 (pc + 2 + 2) .x14 (mappedBytes mapping (metadata + 16) 8)

def threeLoads : SailM Bool := do
  let ok0 ← retireFetched executePrefix
  if !ok0 then pure false else
    let ok1 ← retireFetched executePrefix
    if !ok1 then pure false else retireFetched executePrefix

end Quic.RingTidy.RISCV64
