import Expected.QuicZeroRISCV64Word
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Zero.RISCV64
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
  ∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address : Address),
    Live mapping s pc 0 →
    s.regs.get? .x11 = some address →
    address.toNat % 8 = 0 →
    let next := pc + 2#64
    let staged := put s .nextPC next
    ReadGrant mapping staged address 8 →
    fetchedStep.run s = .ok true (put (put staged .x11 (mappedBytes mapping address 8)) .PC next)

def MappedWriteExpected : Prop :=
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address physical : Address),
    Live mapping s pc 8 → s.regs.get? .x10 = some address →
    address.toNat % 8 = 0 →
    let next := pc + 4#64
    let staged := put s .nextPC next
    OrdinaryWordWrite staged address physical →
    fetchedStep.run s = .ok true (put (patchWord staged physical 0) .PC next)) ∧
  (∀ (mapping : LinuxMapping) (s : RAMMachine) (pc address physical : Address),
    Live mapping s pc 20 → s.regs.get? .x10 = some address →
    let next := pc + 4#64
    let staged := put s .nextPC next
    OrdinaryByteWrite staged address physical →
    fetchedStep.run s = .ok true (put (patchRAM staged physical 0) .PC next))

end Quic.Zero.RISCV64
