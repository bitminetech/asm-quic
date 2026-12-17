import Expected.QuicStreamFreeRISCV64Engine
import Expected.QuicConnFreeExecution
import Expected.QuicConnAtRV
import Expected.QuicStreamAtRV
import Expected.QuicStreamIndexRV
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.ConnFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

def halfword (off : Nat) : BitVec 16 :=
  let text := fetchImage .linuxRV
  text[off + 1]!.toBitVec ++ text[off]!.toBitVec

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (halfword off) then 4 else 2

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, fetchWidth pc off, match off with
    | 2 => [(.write, reg s .x2, 8)]
    | 4 => [(.write, reg s .x2 + 8, 8)]
    | 6 => [(.write, reg s .x2 + 16, 8)]
    | 8 => [(.write, reg s .x2 + 24, 8)]
    | 10 => [(.write, reg s .x2 + 32, 8)]
    | 12 => [(.write, reg s .x2 + 40, 8)]
    | 14 => [(.write, reg s .x2 + 48, 8)]
    | 16 => [(.write, reg s .x2 + 56, 8)]
    | 18 => [(.write, reg s .x2 + 64, 8)]
    | 20 => [(.write, reg s .x2 + 72, 8)]
    | 22 => [(.write, reg s .x2 + 80, 8)]
    | 24 => [(.write, reg s .x2 + 88, 8)]
    | 26 => [(.write, reg s .x2 + 96, 8)]
    | 30 => [(.read, reg s .x11, 8)]
    | 34 => [(.read, reg s .x9 + 2032, 8)]
    | 38 => [(.write, reg s .x2 + 128, 8)]
    | 52 => [(.read, reg s .x31 + 145, 8)]
    | 64 => [(.read, reg s .x31 + 153, 8)]
    | 76 => [(.read, reg s .x6, 8)]
    | 82 => [(.write, reg s .x2 + 128, 8)]
    | 94 => [(.write, reg s .x2 + 128, 8)]
    | 104 => [(.read, reg s .x9 + 328, 8)]
    | 108 => [(.write, reg s .x2 + 128, 8)]
    | 124 => [(.read, reg s .x18 + 368, 8)]
    | 128 => [(.write, reg s .x2 + 128, 8)]
    | 138 => [(.read, reg s .x18 + 392, 8)]
    | 142 => [(.write, reg s .x2 + 128, 8)]
    | 152 => [(.write, reg s .x18 + 368, 8)]
    | 156 => [(.write, reg s .x18 + 392, 8)]
    | 174 => [(.read, reg s .x31 + 137, 8)]
    | 184 => [(.write, reg s .x2 + 112, 8)]
    | 198 => [(.read, reg s .x2 + 120, 8)]
    | 202 => [(.read, reg s .x10 + 24, 8)]
    | 216 => [(.write, reg s .x9 + 2032, 8)]
    | 224 => [(.write, reg s .x31 + 145, 8)]
    | 228 => [(.write, reg s .x9 + 328, 8)]
    | 232 => [(.write, reg s .x9 + 4, 4)]
    | 238 => [(.read, reg s .x2, 8)]
    | 240 => [(.read, reg s .x2 + 8, 8)]
    | 242 => [(.read, reg s .x2 + 16, 8)]
    | 244 => [(.read, reg s .x2 + 24, 8)]
    | 246 => [(.read, reg s .x2 + 32, 8)]
    | 248 => [(.read, reg s .x2 + 40, 8)]
    | 250 => [(.read, reg s .x2 + 48, 8)]
    | 252 => [(.read, reg s .x2 + 56, 8)]
    | 254 => [(.read, reg s .x2 + 64, 8)]
    | 256 => [(.read, reg s .x2 + 72, 8)]
    | 258 => [(.read, reg s .x2 + 80, 8)]
    | 260 => [(.read, reg s .x2 + 88, 8)]
    | 262 => [(.read, reg s .x2 + 96, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_ADDI16SP imm => execute_C_ADDI16SP imm
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs instruction => instruction
  | _ => Quic.HeapFree.RISCV64.expand inst

def retire : SailM Bool :=
  retireFetched (fun inst => Quic.HeapFree.RISCV64.executeLeaf (expand inst))

def retirePart : Part → SailM Bool
  | .wrapper => retire
  | .stream => Quic.StreamFree.RISCV64.retire
  | .heap => Quic.HeapFree.RISCV64.retire
  | .conn => retireFetched Quic.ConnAt.RISCV64.executeSite
  | .index => retireFetched Quic.StreamIndex.RISCV64.executeSite
  | .slot => retireFetched Quic.StreamAt.RISCV64.executeSite

def lookupEvent (half : Nat → BitVec 16) (store : Nat)
    (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  let width := if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (half off) then 4 else 2
  ⟨pc, width, if off = 0 then [(.read, reg s .x11, 8)]
    else if off = 2 then [(.read, reg s .x10, 8)]
    else if off = store then [(.write, reg s .x12, 8)] else []⟩

def observation (k : Part) (base pc : Address) (s : RAMMachine) : Event :=
  let off := (pc - base).toNat
  match k with
  | .wrapper => observe pc off s
  | .stream => Quic.StreamFree.RISCV64.observe pc off s
  | .heap => Quic.HeapFree.RISCV64.observe pc off s
  | .conn => lookupEvent Quic.ConnAt.RISCV64.imageHalf 16 pc off s
  | .index => lookupEvent Quic.StreamIndex.RISCV64.imageHalf 20 pc off s
  | .slot => lookupEvent Quic.StreamAt.RISCV64.imageHalf 14 pc off s

def engine : Engine RAMMachine where
  pc s := s.regs.get? .PC
  instruction k base s e u :=
    (retirePart k).run s = .ok true u ∧
    ∃ pc, s.regs.get? .PC = some pc ∧ e = observation k base pc s

end Quic.ConnFree.RISCV64
