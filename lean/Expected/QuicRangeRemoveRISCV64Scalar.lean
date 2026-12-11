import Expected.QuicRangeRemoveRISCV64Read

noncomputable section
namespace Quic.RangeRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure ScalarInputs where
  link : Address
  space : Address
  cursor : Address
  count : Address
  first : Address
  next : Address
  source : Address

structure ScalarRegisters (p : ScalarInputs) (s : RAMMachine) : Prop where
  link : s.regs.get? .x1 = some p.link
  space : s.regs.get? .x10 = some p.space
  cursor : s.regs.get? .x11 = some p.cursor
  count : s.regs.get? .x12 = some p.count
  first : s.regs.get? .x13 = some p.first
  next : s.regs.get? .x14 = some p.next
  source : s.regs.get? .x15 = some p.source

def scalarSites : List Nat := [4, 6, 10, 14, 18, 22, 26, 30, 48, 50, 52, 56, 58, 60, 62]

def scalarNext (p : ScalarInputs) (pc : Address) : Nat → Address
  | 6 => if p.first.toNat < p.count.toNat then pc+54 else pc+4
  | 10 => if p.count.toNat ≤ p.cursor.toNat then pc+50 else pc+4
  | 22 => if p.count.toNat ≤ p.next.toNat then pc+30 else pc+4
  | 50 => pc-32
  | 58 | 62 => p.link
  | 14 | 18 | 26 => pc+4
  | _ => pc+2

def scalarAfter (p : ScalarInputs) (pc : Address) (s : RAMMachine) : Nat → RAMMachine
  | 4 => put s .x13 12
  | 6 => if p.first.toNat < p.count.toNat then put s .nextPC (pc+54) else s
  | 10 => if p.count.toNat ≤ p.cursor.toNat then put s .nextPC (pc+50) else s
  | 14 => put s .x13 (p.space+80)
  | 18 => put s .x14 (p.cursor+1)
  | 22 => if p.count.toNat ≤ p.next.toNat then put s .nextPC (pc+30) else s
  | 26 => put s .x15 (p.next <<< (4 : Nat))
  | 30 => put s .x15 (p.source+p.first)
  | 48 => put s .x11 p.next
  | 50 => put s .nextPC (pc-32)
  | 52 => put s .x12 (p.count-1)
  | 56 => put s .x10 0
  | 58 | 62 => put s .nextPC p.link
  | 60 => put s .x10 2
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

end Quic.RangeRemove.RISCV64
