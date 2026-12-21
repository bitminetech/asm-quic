import Expected.QuicConnTellLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.ConnTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered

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
    | 38 => [(.read, reg s .x9 + 72, 8)]
    | 58 => [(.read, reg s .x9 + 8, 8)]
    | 78 => [(.read, reg s .x2 + 112, 8)]
    | 94 => [(.write, reg s .x2 + 144, 8)]
    | 96 => [(.write, reg s .x2 + 152, 8)]
    | 112 => [(.read, reg s .x2 + 160, 8)]
    | 130 => [(.read, reg s .x9 + 24, 8)]
    | 134 => [(.write, reg s .x18 + 24, 8)]
    | 138 => [(.read, reg s .x9 + 16, 8)]
    | 146 => [(.write, reg s .x18 + 32, 8)]
    | 150 => [(.read, reg s .x9 + 32, 8)]
    | 154 => [(.write, reg s .x18 + 40, 8)]
    | 170 => [(.write, reg s .x2 + 112, 8)]
    | 182 => [(.read, reg s .x31 + 337, 8)]
    | 186 => [(.write, reg s .x18 + 80, 8)]
    | 202 => [(.write, reg s .x2 + 112, 8)]
    | 210 => [(.read, reg s .x9 + 72, 8)]
    | 222 => [(.write, reg s .x9 + 72, 8)]
    | 226 => [(.read, reg s .x9 + 72, 8)]
    | 238 => [(.read, reg s .x9 + 8, 8)]
    | 252 => [(.read, reg s .x31 + 137, 8)]
    | 264 => [(.write, reg s .x2 + 128, 8)]
    | 278 => [(.read, reg s .x2 + 136, 8)]
    | 282 => [(.read, reg s .x10 + 24, 8)]
    | 290 => [(.write, reg s .x2 + 128, 8)]
    | 292 => [(.read, reg s .x19, 8)]
    | 296 => [(.write, reg s .x2 + 144, 8)]
    | 312 => [(.read, reg s .x9 + 72, 8)]
    | 324 => [(.read, reg s .x9 + 8, 8)]
    | 342 => [(.read, reg s .x9 + 16, 8)]
    | 360 => [(.read, reg s .x2 + 112, 8)]
    | 376 => [(.write, reg s .x2 + 144, 8)]
    | 378 => [(.write, reg s .x2 + 152, 8)]
    | 392 => [(.read, reg s .x2 + 160, 8)]
    | 398 => [(.read, reg s .x9 + 24, 8)]
    | 402 => [(.write, reg s .x18 + 24, 8)]
    | 418 => [(.read, reg s .x2 + 112, 8)]
    | 434 => [(.write, reg s .x2 + 144, 8)]
    | 436 => [(.write, reg s .x2 + 152, 8)]
    | 450 => [(.read, reg s .x2 + 160, 8)]
    | 468 => [(.read, reg s .x9 + 24, 8)]
    | 472 => [(.write, reg s .x18 + 24, 8)]
    | 476 => [(.read, reg s .x9 + 88, 8)]
    | 480 => [(.write, reg s .x18 + 32, 8)]
    | 484 => [(.read, reg s .x9 + 80, 8)]
    | 488 => [(.write, reg s .x18 + 40, 8)]
    | 492 => [(.read, reg s .x9 + 72, 8)]
    | 500 => [(.write, reg s .x9 + 72, 8)]
    | 506 => [(.read, reg s .x2, 8)]
    | 508 => [(.read, reg s .x2 + 8, 8)]
    | 510 => [(.read, reg s .x2 + 16, 8)]
    | 512 => [(.read, reg s .x2 + 24, 8)]
    | 514 => [(.read, reg s .x2 + 32, 8)]
    | 516 => [(.read, reg s .x2 + 40, 8)]
    | 518 => [(.read, reg s .x2 + 48, 8)]
    | 520 => [(.read, reg s .x2 + 56, 8)]
    | 522 => [(.read, reg s .x2 + 64, 8)]
    | 524 => [(.read, reg s .x2 + 72, 8)]
    | 526 => [(.read, reg s .x2 + 80, 8)]
    | 528 => [(.read, reg s .x2 + 88, 8)]
    | 530 => [(.read, reg s .x2 + 96, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_SUB (dst, src) => execute_C_SUB dst src
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_ADDI16SP imm => execute_C_ADDI16SP imm
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SWSP (off, src) => execute_C_SWSP off src
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs instruction => instruction
  | _ => Quic.HeapFree.RISCV64.expand inst

def executeLeaf (inst : instruction) : SailM ExecutionResult :=
  match Quic.HeapFree.RISCV64.expand (expand inst) with
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def retire : SailM Bool :=
  retireFetched executeLeaf

end Quic.ConnTell.RISCV64
