import Expected.QuicRangesRemoveRISCV64Read

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure ScalarInputs where
  link : Address
  space : Address
  cap : Address
  cursor : Address
  count : Address
  first : Address
  next : Address
  source : Address

structure ScalarRegisters (p : ScalarInputs) (s : RAMMachine) : Prop where
  link : s.regs.get? .x1 = some p.link
  space : s.regs.get? .x10 = some p.space
  cap : s.regs.get? .x13 = some p.cap
  cursor : s.regs.get? .x12 = some p.cursor
  count : s.regs.get? .x14 = some p.count
  first : s.regs.get? .x15 = some p.first
  next : s.regs.get? .x16 = some p.next
  source : s.regs.get? .x17 = some p.source

def scalarSites : List Nat := [8, 12, 16, 20, 24, 28, 32, 50, 52, 54, 60, 62, 64, 66]

def scalarNext (p : ScalarInputs) (pc : Address) : Nat → Address
  | 8 => if p.cap.toNat < p.count.toNat then pc+56 else pc+4
  | 12 => if p.count.toNat ≤ p.cursor.toNat then pc+52 else pc+4
  | 24 => if p.count.toNat ≤ p.next.toNat then pc+30 else pc+4
  | 52 => pc-32
  | 62 | 66 => p.link
  | 16 | 20 | 28 => pc+4
  | _ => pc+2

def scalarAfter (p : ScalarInputs) (pc : Address) (s : RAMMachine) : Nat → RAMMachine
  | 8 => if p.cap.toNat < p.count.toNat then put s .nextPC (pc+56) else s
  | 12 => if p.count.toNat ≤ p.cursor.toNat then put s .nextPC (pc+52) else s
  | 16 => put s .x15 (p.space+8)
  | 20 => put s .x16 (p.cursor+1)
  | 24 => if p.count.toNat ≤ p.next.toNat then put s .nextPC (pc+30) else s
  | 28 => put s .x17 (p.next <<< (4 : Nat))
  | 32 => put s .x17 (p.source+p.first)
  | 50 => put s .x12 p.next
  | 52 => put s .nextPC (pc-32)
  | 54 => put s .x14 (p.count-1)
  | 60 => put s .x10 0
  | 62 | 66 => put s .nextPC p.link
  | 64 => put s .x10 2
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

end Quic.RangesRemove.RISCV64
