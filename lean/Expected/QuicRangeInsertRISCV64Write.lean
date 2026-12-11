import Expected.QuicRangeInsertRISCV64Read
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def writeSite : Nat → Option (Nat × Register × Register × Address)
  | 50 => some (4, .x16, .x17, 0)
  | 54 => some (4, .x16, .x5, 8)
  | 68 => some (4, .x16, .x12, 0)
  | 72 => some (4, .x16, .x12, 8)
  | 78 => some (2, .x10, .x13, 72)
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

end Quic.RangeInsert.RISCV64
