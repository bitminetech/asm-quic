import Expected.QuicRangesRemoveRISCV64Read
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def writeSite : Nat → Option (Nat × Register × Register × Address)
  | 38 => some (4, .x17, .x13, -16)
  | 46 => some (4, .x17, .x13, -8)
  | _ => none

def WriteExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc pointer physical value : Address)
      (offset width : Nat) (base src : Register) (off : Address)
      (baseType : RegisterType base = Address) (srcType : RegisterType src = Address),
    writeSite offset = some (width, base, src, off) →
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2)) →
    let s := put m .nextPC (pc + BitVec.ofNat 64 width)
    s.regs.get? base = some (cast baseType.symm pointer) →
    s.regs.get? src = some (cast srcType.symm value) →
    OrdinaryWordWrite s (pointer + off) physical →
    (pointer + off).toNat % 8 = 0 →
    retire.run m = .ok true (put (patchWord s physical value) .PC (pc + BitVec.ofNat 64 width))

def ByteWriteExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc pointer physical value : Address),
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword 56) (halfword 58) →
    let s := put m .nextPC (pc + 4)
    s.regs.get? .x10 = some pointer →
    s.regs.get? .x14 = some value →
    OrdinaryByteWrite s pointer physical →
    retire.run m = .ok true (put (patchRAM s physical (value.truncate 8)) .PC (pc + 4))

end Quic.RangesRemove.RISCV64
