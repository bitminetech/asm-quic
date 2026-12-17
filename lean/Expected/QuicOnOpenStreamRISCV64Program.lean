import Expected.QuicOnOpenStreamLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.OnOpenStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered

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
    | 40 => [(.read, reg s .x2 + 80, 8)]
    | 48 => [(.read, reg s .x9 + 8, 8)]
    | 60 => [(.write, reg s .x2 + 88, 8)]
    | 62 => [(.read, reg s .x21 + 24, 8)]
    | 66 => [(.write, reg s .x2 + 96, 8)]
    | 80 => [(.read, reg s .x2 + 80, 8)]
    | 82 => [(.write, reg s .x2 + 112, 8)]
    | 98 => [(.write, reg s .x2 + 128, 8)]
    | 100 => [(.write, reg s .x2 + 136, 8)]
    | 114 => [(.read, reg s .x2 + 144, 8)]
    | 118 => [(.read, reg s .x21 + 16, 8)]
    | 122 => [(.write, reg s .x6 + 24, 8)]
    | 126 => [(.read, reg s .x21 + 24, 8)]
    | 130 => [(.write, reg s .x6 + 32, 8)]
    | 134 => [(.read, reg s .x2, 8)]
    | 136 => [(.read, reg s .x2 + 8, 8)]
    | 138 => [(.read, reg s .x2 + 16, 8)]
    | 140 => [(.read, reg s .x2 + 24, 8)]
    | 142 => [(.read, reg s .x2 + 32, 8)]
    | 144 => [(.read, reg s .x2 + 40, 8)]
    | 146 => [(.read, reg s .x2 + 48, 8)]
    | 148 => [(.read, reg s .x2 + 56, 8)]
    | 150 => [(.read, reg s .x2 + 64, 8)]
    | 152 => [(.read, reg s .x2 + 72, 8)]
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

end Quic.OnOpenStream.RISCV64
