import Models.QuicDerIntGetRISCV64
import Expected.QuicDerSigGetLinked

noncomputable section

namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.DerIntGet.RISCV64 (r)
open Quic.RISCV64.LinuxRAM

def fetchBytes : List (BitVec 8) := imageRISCV64.map UInt8.toBitVec

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

def expandedAt : Nat → Option (Nat × instruction)
  | 0 => some (4, .ITYPE ((-80), r 2, r 2, .ADDI))
  | 4 => some (4, .STORE (64, r 1, r 2, 8))
  | 8 => some (4, .LOAD (8, r 11, r 5, false, 8))
  | 12 => some (4, .ITYPE (8, r 0, r 6, .ADDI))
  | 16 => some (4, .BTYPE (168, r 6, r 5, .BLTU))
  | 20 => some (4, .LOAD (16, r 11, r 5, false, 8))
  | 24 => some (4, .ITYPE (64, r 0, r 6, .ADDI))
  | 28 => some (4, .BTYPE (156, r 6, r 5, .BLTU))
  | 32 => some (4, .STORE (40, r 10, r 2, 8))
  | 36 => some (4, .STORE (48, r 12, r 2, 8))
  | 40 => some (4, .STORE (56, r 13, r 2, 8))
  | 44 => some (4, .LOAD (0, r 11, r 5, false, 8))
  | 48 => some (4, .ITYPE (8, r 0, r 6, .ADDI))
  | 52 => some (4, .BTYPE (140, r 6, r 5, .BLTU))
  | 56 => some (4, .ITYPE (72, r 0, r 6, .ADDI))
  | 60 => some (4, .BTYPE (132, r 5, r 6, .BLTU))
  | 64 => some (4, .LOAD (0, r 10, r 6, true, 1))
  | 68 => some (4, .ITYPE (48, r 0, r 7, .ADDI))
  | 72 => some (4, .BTYPE (120, r 7, r 6, .BNE))
  | 76 => some (4, .LOAD (1, r 10, r 6, true, 1))
  | 80 => some (4, .ITYPE ((-2), r 5, r 7, .ADDI))
  | 84 => some (4, .BTYPE (108, r 7, r 6, .BNE))
  | 88 => some (4, .STORE (0, r 5, r 2, 8))
  | 92 => some (4, .ITYPE (2, r 0, r 5, .ADDI))
  | 96 => some (4, .STORE (8, r 5, r 2, 8))
  | 100 => some (4, .ITYPE (8, r 0, r 5, .ADDI))
  | 104 => some (4, .STORE (16, r 5, r 2, 8))
  | 108 => some (4, .ITYPE (32, r 0, r 5, .ADDI))
  | 112 => some (4, .STORE (24, r 5, r 2, 8))
  | 116 => some (4, .ITYPE (0, r 2, r 11, .ADDI))
  | 120 => some (4, .ITYPE (32, r 2, r 12, .ADDI))
  | 124 => some (4, .JAL ((-380), r 1))
  | 128 => some (4, .LOAD (32, r 2, r 5, false, 8))
  | 132 => some (4, .BTYPE (60, r 0, r 5, .BEQ))
  | 136 => some (4, .STORE (8, r 5, r 2, 8))
  | 140 => some (4, .LOAD (40, r 2, r 10, false, 8))
  | 144 => some (4, .ITYPE (0, r 2, r 11, .ADDI))
  | 148 => some (4, .ITYPE (32, r 2, r 12, .ADDI))
  | 152 => some (4, .LOAD (56, r 2, r 13, false, 8))
  | 156 => some (4, .ITYPE (32, r 13, r 13, .ADDI))
  | 160 => some (4, .JAL ((-416), r 1))
  | 164 => some (4, .LOAD (32, r 2, r 5, false, 8))
  | 168 => some (4, .LOAD (0, r 2, r 6, false, 8))
  | 172 => some (4, .BTYPE (20, r 6, r 5, .BNE))
  | 176 => some (4, .ITYPE (1, r 0, r 5, .ADDI))
  | 180 => some (4, .JAL (16, r 0))
  | 184 => some (4, .ITYPE (1, r 0, r 10, .ADDI))
  | 188 => some (4, .JAL (20, r 0))
  | 192 => some (4, .ITYPE (0, r 0, r 5, .ADDI))
  | 196 => some (4, .LOAD (48, r 2, r 12, false, 8))
  | 200 => some (4, .STORE (0, r 5, r 12, 8))
  | 204 => some (4, .ITYPE (0, r 0, r 10, .ADDI))
  | 208 => some (4, .LOAD (64, r 2, r 1, false, 8))
  | 212 => some (4, .ITYPE (80, r 2, r 2, .ADDI))
  | 216 => some (4, .JALR (0, r 1, r 0))
  | _ => none

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, Quic.DerIntGet.RISCV64.expand (← encdec_compressed_backwards low))
  else
    return (4, Quic.DerIntGet.RISCV64.expand (← encdec_backwards (halfword (offset + 2) ++ low)))

/-- The shared machine execution fetches and retires Sail instructions from
the live RAM. Both the wrapper and its checked callee use this relation. -/
abbrev Executes := Quic.DerIntGet.RISCV64.Executes

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (offset : Nat), offset ∈ offsetsRISCV64 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    (decodeAt offset).run m = .ok (expandedAt offset).get! m

def FetchDecodeExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (offset : Nat),
    offset ∈ offsetsRISCV64 →
    m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    m.regs.get? .misa = some 0x800000000014112d#64 →
    InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2)) →
    Quic.DerIntGet.RISCV64.fetchDecode.run m = .ok (expandedAt offset) m

end Quic.DerSigGet.RISCV64
