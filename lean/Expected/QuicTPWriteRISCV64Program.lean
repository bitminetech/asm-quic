import Expected.QuicTPWriteLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered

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
    | 34 => [(.write, reg s .x2 + 128, 8)]
    | 38 => [(.read, reg s .x8 + 80, 8)]
    | 40 => [(.write, reg s .x2 + 136, 8)]
    | 42 => [(.write, reg s .x2 + 112, 8)]
    | 44 => [(.write, reg s .x2 + 120, 8)]
    | 62 => [(.read, reg s .x2 + 136, 8)]
    | 66 => [(.read, reg s .x2 + 144, 8)]
    | 70 => [(.read, reg s .x11, 1)]
    | 74 => [(.write, reg s .x10, 1)]
    | 92 => [(.write, reg s .x2 + 136, 8)]
    | 94 => [(.write, reg s .x2 + 112, 8)]
    | 96 => [(.write, reg s .x2 + 120, 8)]
    | 114 => [(.read, reg s .x2 + 136, 8)]
    | 118 => [(.read, reg s .x2 + 144, 8)]
    | 122 => [(.read, reg s .x11, 1)]
    | 126 => [(.write, reg s .x10, 1)]
    | 140 => [(.read, reg s .x8 + 104, 8)]
    | 142 => [(.write, reg s .x2 + 136, 8)]
    | 144 => [(.write, reg s .x2 + 112, 8)]
    | 146 => [(.write, reg s .x2 + 120, 8)]
    | 164 => [(.read, reg s .x2 + 136, 8)]
    | 168 => [(.read, reg s .x2 + 144, 8)]
    | 172 => [(.read, reg s .x11, 1)]
    | 176 => [(.write, reg s .x10, 1)]
    | 190 => [(.read, reg s .x8 + 112, 8)]
    | 192 => [(.write, reg s .x2 + 136, 8)]
    | 194 => [(.write, reg s .x2 + 112, 8)]
    | 196 => [(.write, reg s .x2 + 120, 8)]
    | 214 => [(.read, reg s .x2 + 136, 8)]
    | 218 => [(.read, reg s .x2 + 144, 8)]
    | 222 => [(.read, reg s .x11, 1)]
    | 226 => [(.write, reg s .x10, 1)]
    | 240 => [(.read, reg s .x8 + 112, 8)]
    | 242 => [(.write, reg s .x2 + 136, 8)]
    | 244 => [(.write, reg s .x2 + 112, 8)]
    | 246 => [(.write, reg s .x2 + 120, 8)]
    | 264 => [(.read, reg s .x2 + 136, 8)]
    | 268 => [(.read, reg s .x2 + 144, 8)]
    | 272 => [(.read, reg s .x11, 1)]
    | 276 => [(.write, reg s .x10, 1)]
    | 290 => [(.read, reg s .x8 + 120, 8)]
    | 292 => [(.write, reg s .x2 + 136, 8)]
    | 294 => [(.write, reg s .x2 + 112, 8)]
    | 296 => [(.write, reg s .x2 + 120, 8)]
    | 314 => [(.read, reg s .x2 + 136, 8)]
    | 318 => [(.read, reg s .x2 + 144, 8)]
    | 322 => [(.read, reg s .x11, 1)]
    | 326 => [(.write, reg s .x10, 1)]
    | 340 => [(.write, reg s .x10, 1)]
    | 344 => [(.write, reg s .x10 + 1, 1)]
    | 350 => [(.write, reg s .x10 + 2, 1)]
    | 356 => [(.write, reg s .x10 + 3, 1)]
    | 370 => [(.read, reg s .x11, 1)]
    | 374 => [(.write, reg s .x10, 1)]
    | 386 => [(.read, reg s .x9 + 16, 8)]
    | 394 => [(.write, reg s .x10, 1)]
    | 398 => [(.read, reg s .x9 + 232, 8)]
    | 400 => [(.write, reg s .x10 + 1, 1)]
    | 412 => [(.read, reg s .x11, 1)]
    | 416 => [(.write, reg s .x10, 1)]
    | 434 => [(.write, reg s .x18, 8)]
    | 440 => [(.read, reg s .x2, 8)]
    | 442 => [(.read, reg s .x2 + 8, 8)]
    | 444 => [(.read, reg s .x2 + 16, 8)]
    | 446 => [(.read, reg s .x2 + 24, 8)]
    | 448 => [(.read, reg s .x2 + 32, 8)]
    | 450 => [(.read, reg s .x2 + 40, 8)]
    | 452 => [(.read, reg s .x2 + 48, 8)]
    | 454 => [(.read, reg s .x2 + 56, 8)]
    | 456 => [(.read, reg s .x2 + 64, 8)]
    | 458 => [(.read, reg s .x2 + 72, 8)]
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
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs instruction => instruction
  | _ => Quic.HeapFree.RISCV64.expand inst

def executeLeaf (inst : instruction) : SailM ExecutionResult :=
  match Quic.HeapFree.RISCV64.expand (expand inst) with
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

end Quic.TPWrite.RISCV64
