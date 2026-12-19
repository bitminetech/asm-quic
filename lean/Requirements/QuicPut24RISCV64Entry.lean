import Models.QuicPut24RISCV64
import Models.RISCV64StableRAM
import Proofs.Baseline

noncomputable section
namespace Quic.Put24.RISCV64Entry
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Put24.RISCV64 Quic.RISCV64.LinuxRAM

/-- Initial platform and architectural premises. Executable granule upper
    halves of compressed instructions are not fixed by the candidate image. -/
structure Entry (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop)
    (s : Machine) (pc input output physical0 physical1 physical2 target : Address)
    (firstHigh lastHigh : BitVec 16) (status : BitVec 64) (mode : SATPMode) : Prop where
  platform : StableOrdinaryRAM s mapping footprint scope
  codeScope : ∀ a ∈ [pc, pc + 2, pc + 6, pc + 10, pc + 14, pc + 18, pc + 22, pc + 24],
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
  outputRegion : (Quic.Baseline.Region.mk output 3).Valid
  codeRegion : (Quic.Baseline.Region.mk pc 26).Valid
  inputOutput : (Quic.Baseline.Region.mk input 8).Disjoint (Quic.Baseline.Region.mk output 3)
  codeOutput : (Quic.Baseline.Region.mk pc 26).Disjoint (Quic.Baseline.Region.mk output 3)
  physicalDistinct01 : physical0 ≠ physical1
  physicalDistinct02 : physical0 ≠ physical2
  physicalDistinct12 : physical1 ≠ physical2
  sep0 : ¬ footprint physical0.toNat
  sep1 : ¬ footprint physical1.toNat
  sep2 : ¬ footprint physical2.toNat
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
  write2 : OrdinaryByteWrite s (output + sign_extend (m := 64) (2 : BitVec 12)) physical2
  aligned0 : Sail.BitVec.access pc 0 = 0#1
  aligned2 : Sail.BitVec.access (pc + 2) 0 = 0#1
  aligned6 : Sail.BitVec.access (pc + 6) 0 = 0#1
  aligned10 : Sail.BitVec.access (pc + 10) 0 = 0#1
  aligned14 : Sail.BitVec.access (pc + 14) 0 = 0#1
  aligned18 : Sail.BitVec.access (pc + 18) 0 = 0#1
  aligned22 : Sail.BitVec.access (pc + 22) 0 = 0#1
  aligned24 : Sail.BitVec.access (pc + 24) 0 = 0#1
  fetch0 : InitialFetchGranules mapping s pc 0x6110 firstHigh
  fetch2 : InitialFetchGranules mapping s (pc + 2) 0x5293 0x0106
  fetch6 : InitialFetchGranules mapping s (pc + 6) 0x8023 0x0055
  fetch10 : InitialFetchGranules mapping s (pc + 10) 0x5293 0x0086
  fetch14 : InitialFetchGranules mapping s (pc + 14) 0x80a3 0x0055
  fetch18 : InitialFetchGranules mapping s (pc + 18) 0x8123 0x00c5
  fetch22 : InitialFetchGranules mapping s (pc + 22) 0x4501 0x8082
  fetch24 : InitialFetchGranules mapping s (pc + 24) 0x8082 lastHigh

end Quic.Put24.RISCV64Entry
