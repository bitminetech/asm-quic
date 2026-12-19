import Models.QuicVput2RISCV64
import Models.RISCV64StableRAM
import Proofs.Baseline

noncomputable section
namespace Quic.Vput2.RISCV64Entry
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Vput2.RISCV64 Quic.RISCV64.LinuxRAM

/-- Initial platform and architectural premises. Executable granule upper
    halves of compressed instructions are not fixed by the candidate image. -/
structure Entry (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (s : Machine) (pc input output physical0 physical1 target : Address)
    (firstHigh lastHigh : BitVec 16) (status : BitVec 64) (mode : SATPMode) : Prop where
  platform : StableOrdinaryRAM s mapping footprint scope
  codeScope : ∀ a ∈ [pc, pc + 2, pc + 6, pc + 10, pc + 14, pc + 18, pc + 20],
    scope a 4 (.InstructionFetch ()) ∧ scope a 2 (.InstructionFetch ()) ∧
    scope (a + 2) 2 (.InstructionFetch ())
  inputScope : scope input 8 (.Load .Data)
  pcReg : s.regs.get? .PC = some pc
  inputReg : s.regs.get? .x10 = some input
  outputReg : s.regs.get? .x11 = some output
  link : s.regs.get? .x1 = some target
  targetAligned : Sail.BitVec.access target 0 = 0#1
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  inputRegion : (Quic.Baseline.Region.mk input 8).Valid
  outputRegion : (Quic.Baseline.Region.mk output 8).Valid
  codeRegion : (Quic.Baseline.Region.mk pc 22).Valid
  inputOutput : (Quic.Baseline.Region.mk input 8).Disjoint (Quic.Baseline.Region.mk output 8)
  codeOutput : (Quic.Baseline.Region.mk pc 22).Disjoint (Quic.Baseline.Region.mk output 8)
  valueBound : (mappedBytes mapping input 8).toNat < 16384
  physicalDistinct01 : physical0 ≠ physical1
  sep0 : ¬ footprint physical0.toNat
  sep1 : ¬ footprint physical1.toNat
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  privilege : s.regs.get? .cur_privilege = some .User
  statusReg : s.regs.get? .mstatus = some status
  mp : _get_Mstatus_MPRV status = 0#1
  modeGrant : (translationMode .User).run s = .ok mode s
  unmasked : (transform_effective_address (.Virtaddr input) (.Load .Data)).run s = .ok (.Virtaddr input) s
  read : OrdinaryRead mapping s input 8 (.Load .Data)
  write0 : OrdinaryByteWrite s (output + sign_extend (m := 64) (0 : BitVec 12)) physical0
  write1 : OrdinaryByteWrite s (output + sign_extend (m := 64) (1 : BitVec 12)) physical1
  aligned0 : Sail.BitVec.access pc 0 = 0#1
  aligned2 : Sail.BitVec.access (pc + 2) 0 = 0#1
  aligned6 : Sail.BitVec.access (pc + 6) 0 = 0#1
  aligned10 : Sail.BitVec.access (pc + 10) 0 = 0#1
  aligned14 : Sail.BitVec.access (pc + 14) 0 = 0#1
  aligned18 : Sail.BitVec.access (pc + 18) 0 = 0#1
  aligned20 : Sail.BitVec.access (pc + 20) 0 = 0#1
  fetch0 : InitialFetchGranules mapping s pc 0x6110 firstHigh
  fetch2 : InitialFetchGranules mapping s (pc + 2) 0x5693 0x0086
  fetch6 : InitialFetchGranules mapping s (pc + 6) 0xe693 0x0406
  fetch10 : InitialFetchGranules mapping s (pc + 10) 0x8023 0x00d5
  fetch14 : InitialFetchGranules mapping s (pc + 14) 0x80a3 0x00c5
  fetch18 : InitialFetchGranules mapping s (pc + 18) 0x4501 0x8082
  fetch20 : InitialFetchGranules mapping s (pc + 20) 0x8082 lastHigh

end Quic.Vput2.RISCV64Entry
