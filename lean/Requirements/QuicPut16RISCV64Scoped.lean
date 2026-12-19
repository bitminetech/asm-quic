import Models.QuicPut16RISCV64
import Models.RISCV64StableRAM
import Reference.QuicPut16

noncomputable section
namespace Quic.Put16.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Entry requirements for the scoped Linux RV64GC model. The platform owns
ordinary-memory, mapping and physical alias guarantees; the caller owns live,
disjoint buffers and initializes the input. They do not constrain its value
or the prior output bytes. Fetch grants are for the entry state, never claims
about intermediate retirements. This is not yet a full equal baseline. -/
structure ScopedEntry (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  platform : StableOrdinaryRAM s mapping footprint scope
  atPC : s.regs.get? .PC = some pc
  argInput : s.regs.get? .x10 = some input
  argOutput : s.regs.get? .x11 = some output
  link : s.regs.get? .x1 = some target
  instructionAlignment : Sail.BitVec.access pc 0 = 0#1
  targetAlignment : Sail.BitVec.access target 0 = 0#1
  noCodeWrap : pc.toNat + 22 < 2 ^ 64
  inputAlignment : input.toNat % 8 = 0
  outputAlignment : output.toNat % 8 = 0
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  privilege : s.regs.get? .cur_privilege = some .User
  /-- The platform supplies an ordinary, untagged input address for the model's
  effective-address transformation. -/
  inputUnmasked : (transform_effective_address (.Virtaddr input) (.Load .Data)).run s =
    .ok (.Virtaddr input) s
  inputRead4 : OrdinaryRead mapping s input 4 (.Load .Data)
  inputRead1 : OrdinaryRead mapping s input 1 (.Load .Data)
  outputWrite0 : OrdinaryByteWrite s output firstPhysical
  outputWrite1 : OrdinaryByteWrite s (output + 1#64) secondPhysical
  firstSeparate : ¬ footprint firstPhysical.toNat
  secondSeparate : ¬ footprint secondPhysical.toNat
  distinctOutput : firstPhysical ≠ secondPhysical
  inputScope4 : scope input 4 (.Load .Data)
  inputScope1 : scope input 1 (.Load .Data)
  fetchScope : ∀ off ∈ offsets,
    scope (pc + BitVec.ofNat 64 off) 4 (.InstructionFetch ()) ∧
    scope (pc + BitVec.ofNat 64 off) 2 (.InstructionFetch ()) ∧
    scope (pc + BitVec.ofNat 64 off + 2#64) 2 (.InstructionFetch ())
  fetch0 : InitialFetchGranules mapping s pc 0x6603 0x0005
  fetch1 : ∃ high, InitialFetchGranules mapping s (pc + 4#64) 0x8221 high
  fetch2 : InitialFetchGranules mapping s (pc + 6#64) 0x8023 0x00c5
  fetch3 : InitialFetchGranules mapping s (pc + 10#64) 0x4603 0x0005
  fetch4 : InitialFetchGranules mapping s (pc + 14#64) 0x80a3 0x00c5
  fetch5 : ∃ high, InitialFetchGranules mapping s (pc + 18#64) 0x4501 high
  fetch6 : ∃ high, InitialFetchGranules mapping s (pc + 20#64) 0x8082 high

/-- Candidate entry-to-return statement. Access tracing, physical timing,
full ABI preservation and actual linked-artifact binding remain separate, so
this scoped target must not be registered as an equal proof. -/
def ScopedExpected : Prop := ∀ (s : RAMMachine) (pc input output firstPhysical secondPhysical target : Address)
    (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop),
    ScopedEntry s pc input output firstPhysical secondPhysical target mapping footprint scope →
    (retireSteps 7).run s = .ok true
      (expectedState s pc ((mappedBytes mapping input 4).zeroExtend 64)
        ((mappedBytes mapping input 1).zeroExtend 64) firstPhysical secondPhysical target)

end Quic.Put16.RISCV64
