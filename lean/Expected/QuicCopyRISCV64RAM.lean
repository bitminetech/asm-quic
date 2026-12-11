import Expected.QuicCopyRISCV64Word
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure ReadGrant (mapping : LinuxMapping) (s : RAMMachine) (address : Address) (bytes : Nat) : Prop where
  unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s
  granted : OrdinaryRead mapping s address bytes (.Load .Data)

def MappedReadExpected : Prop :=
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address : Address) (offset : Nat) (reg : Register)
    (isGPR : RegisterType reg = Address),
    (offset = 0 ∧ reg = .x12 ∨ offset = 16 ∧ reg = .x11) →
    Live mapping s pc offset →
    s.regs.get? reg = some (isGPR.symm ▸ address) →
    address.toNat % 8 = 0 →
    let next := pc + 2#64
    let staged := put s .nextPC next
    ReadGrant mapping staged address 8 →
    let word := mappedBytes mapping address 8
    let dst := if offset = 0 then put staged .x12 word else put staged .x15 word
    fetchedStep.run s = .ok true (put dst .PC next)) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address : Address),
    Live mapping s pc 30 →
    s.regs.get? .x11 = some address →
    let next := pc + 4#64
    let staged := put s .nextPC next
    ReadGrant mapping staged address 1 →
    fetchedStep.run s = .ok true
      (put (put staged .x15 ((mappedBytes mapping address 1).zeroExtend 64)) .PC next))

def MappedWriteExpected : Prop :=
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address physical word : Address),
    Live mapping s pc 18 → s.regs.get? .x10 = some address → s.regs.get? .x15 = some word →
    address.toNat % 8 = 0 →
    let next := pc + 2#64
    let staged := put s .nextPC next
    OrdinaryWordWrite staged address physical →
    fetchedStep.run s = .ok true (put (patchWord staged physical word) .PC next)) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address physical word : Address),
    Live mapping s pc 34 → s.regs.get? .x10 = some address → s.regs.get? .x15 = some word →
    let next := pc + 4#64
    let staged := put s .nextPC next
    OrdinaryByteWrite staged address physical →
    fetchedStep.run s = .ok true (put (patchRAM staged physical (word.truncate 8)) .PC next))

end Quic.Copy.RISCV64
