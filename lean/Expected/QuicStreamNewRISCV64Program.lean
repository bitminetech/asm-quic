import Expected.QuicStreamNewLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.StreamNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered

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
    | 32 => [(.read, reg s .x25 + 928, 8)]
    | 50 => [(.write, reg s .x2 + 112, 8)]
    | 62 => [(.read, reg s .x8, 8)]
    | 66 => [(.read, reg s .x2 + 120, 8)]
    | 74 => [(.write, reg s .x2 + 112, 8)]
    | 88 => [(.read, reg s .x2 + 120, 8)]
    | 90 => [(.write, reg s .x20 + 8, 8)]
    | 94 => [(.read, reg s .x9, 4)]
    | 98 => [(.write, reg s .x20 + 16, 8)]
    | 102 => [(.read, reg s .x8 + 8, 8)]
    | 104 => [(.read, reg s .x8 + 16, 8)]
    | 108 => [(.write, reg s .x20 + 32, 8)]
    | 112 => [(.write, reg s .x20 + 40, 8)]
    | 126 => [(.write, reg s .x20 + 48, 8)]
    | 132 => [(.write, reg s .x20 + 328, 8)]
    | 136 => [(.read, reg s .x25 + 128, 8)]
    | 140 => [(.write, reg s .x20 + 336, 8)]
    | 148 => [(.read, reg s .x31 + 17, 8)]
    | 154 => [(.read, reg s .x31 + 25, 8)]
    | 158 => [(.write, reg s .x20 + 120, 8)]
    | 162 => [(.read, reg s .x31 + 137, 8)]
    | 166 => [(.write, reg s .x20 + 24, 8)]
    | 174 => [(.write, reg s .x2 + 112, 8)]
    | 188 => [(.read, reg s .x2 + 120, 8)]
    | 194 => [(.write, reg s .x31 + 137, 8)]
    | 200 => [(.read, reg s .x2, 8)]
    | 202 => [(.read, reg s .x2 + 8, 8)]
    | 204 => [(.read, reg s .x2 + 16, 8)]
    | 206 => [(.read, reg s .x2 + 24, 8)]
    | 208 => [(.read, reg s .x2 + 32, 8)]
    | 210 => [(.read, reg s .x2 + 40, 8)]
    | 212 => [(.read, reg s .x2 + 48, 8)]
    | 214 => [(.read, reg s .x2 + 56, 8)]
    | 216 => [(.read, reg s .x2 + 64, 8)]
    | 218 => [(.read, reg s .x2 + 72, 8)]
    | 220 => [(.read, reg s .x2 + 80, 8)]
    | 222 => [(.read, reg s .x2 + 88, 8)]
    | 224 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.StreamNew.RISCV64
