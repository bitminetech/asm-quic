import Expected.QuicRangeInsertRISCV64Read

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure ScalarInputs where
  link : Address
  space : Address
  index : Address
  count : Address
  first : Address
  cursor : Address
  address : Address

structure ScalarRegisters (p : ScalarInputs) (s : RAMMachine) : Prop where
  link : s.regs.get? .x1 = some p.link
  space : s.regs.get? .x10 = some p.space
  index : s.regs.get? .x11 = some p.index
  count : s.regs.get? .x13 = some p.count
  first : s.regs.get? .x14 = some p.first
  cursor : s.regs.get? .x15 = some p.cursor
  address : s.regs.get? .x16 = some p.address

def scalarSites : List Nat := [4, 6, 10, 14, 18, 22, 26, 30, 32, 36, 40, 58, 60, 62, 66, 76, 80, 82, 84, 86]

def scalarNext (p : ScalarInputs) (pc : Address) : Nat → Address
  | 6 => if p.first.toNat < p.count.toNat then pc+78 else pc+4
  | 10 => if p.count.toNat < p.index.toNat then pc+74 else pc+4
  | 14 => if p.index = p.first then pc+66 else pc+4
  | 18 => if p.count.toNat < p.first.toNat then pc+6 else pc+4
  | 32 => if p.cursor.toNat ≤ p.index.toNat then pc+30 else pc+4
  | 60 => pc-28
  | 82 | 86 => p.link
  | 26 | 36 | 62 => pc+4
  | _ => pc+2

def scalarAfter (p : ScalarInputs) (pc : Address) (s : RAMMachine) : Nat → RAMMachine
  | 4 => put s .x14 12
  | 6 => if p.first.toNat < p.count.toNat then put s .nextPC (pc+78) else s
  | 10 => if p.count.toNat < p.index.toNat then put s .nextPC (pc+74) else s
  | 14 => if p.index = p.first then put s .nextPC (pc+66) else s
  | 18 => if p.count.toNat < p.first.toNat then put s .nextPC (pc+6) else s
  | 22 => put s .x13 (p.count-1)
  | 26 => put s .x14 (p.space+80)
  | 30 => put s .x15 p.count
  | 32 => if p.cursor.toNat ≤ p.index.toNat then put s .nextPC (pc+30) else s
  | 36 => put s .x16 (p.cursor <<< (4 : Nat))
  | 40 | 66 => put s .x16 (p.address+p.first)
  | 58 => put s .x15 (p.cursor-1)
  | 60 => put s .nextPC (pc-28)
  | 62 => put s .x16 (p.index <<< (4 : Nat))
  | 76 => put s .x13 (p.count+1)
  | 80 => put s .x10 0
  | 82 | 86 => put s .nextPC p.link
  | 84 => put s .x10 2
  | _ => s

def ScalarExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (p : ScalarInputs) (pc : Address) (off : Nat),
    off ∈ scalarSites →
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword off) (halfword (off + 2)) →
    let width := (expandedAt off).get!.1
    let s := put m .nextPC (pc + BitVec.ofNat 64 width)
    ScalarRegisters p s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    Sail.BitVec.access (scalarNext p pc off) 0 = 0#1 →
    retire.run m = .ok true (put (scalarAfter p pc s off) .PC (scalarNext p pc off))

end Quic.RangeInsert.RISCV64
