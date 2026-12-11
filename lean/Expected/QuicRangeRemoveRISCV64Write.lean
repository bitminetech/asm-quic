import Expected.QuicRangeRemoveRISCV64Read
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.RangeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def writeSite : Nat → Option (Nat × Register × Register × Address)
  | 40 => some (4, .x15, .x16, -16)
  | 44 => some (4, .x15, .x17, -8)
  | 54 => some (2, .x10, .x12, 72)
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

end Quic.RangeRemove.RISCV64
