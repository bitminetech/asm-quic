import Expected.QuicEqualRISCV64Step
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine) (address : Address) (bytes : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s
  granted : OrdinaryRead mapping s address bytes (.Load .Data)

def MappedCountExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address : Address),
    Live mapping s pc 0 → s.regs.get? .x12 = some address → address.toNat % 8 = 0 →
    let next := pc + 2#64
    let staged := put s .nextPC next
    ReadGrant mapping staged address 8 →
    fetchedStep.run s =
      .ok true (put (put staged .x12 (mappedBytes mapping address 8)) .PC next)

inductive MappedInputSite : Nat → Register → Register → Prop
  | first : MappedInputSite 6 .x10 .x15
  | second : MappedInputSite 10 .x11 .x16

def MappedInputExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address : Address) (off : Nat)
    (src dst : Register) (srcType : RegisterType src = Address) (dstType : RegisterType dst = Address),
    MappedInputSite off src dst → Live mapping s pc off →
    s.regs.get? src = some (srcType.symm ▸ address) →
    let next := pc + 4#64
    let staged := put s .nextPC next
    ReadGrant mapping staged address 1 →
    fetchedStep.run s =
      .ok true (put (put staged dst (dstType.symm ▸ (mappedBytes mapping address 1).zeroExtend 64)) .PC next)

def MappedWriteExpected : Prop :=
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address physical word : Address),
    Live mapping s pc 32 → s.regs.get? .x13 = some address → s.regs.get? .x14 = some word →
    address.toNat % 8 = 0 →
    let next := pc + 2#64
    let staged := put s .nextPC next
    OrdinaryWordWrite staged address physical →
    fetchedStep.run s = .ok true (put (patchWord staged physical word) .PC next)

end Quic.Equal.RISCV64
