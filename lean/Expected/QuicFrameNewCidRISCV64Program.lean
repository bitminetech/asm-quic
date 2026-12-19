import Expected.QuicFrameNewCidLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.FrameNewCid.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered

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
    | 28 => [(.read, reg s .x11, 8)]
    | 32 => [(.read, reg s .x11 + 8, 8)]
    | 36 => [(.read, reg s .x11 + 16, 8)]
    | 38 => [(.write, reg s .x2 + 80, 8)]
    | 54 => [(.read, reg s .x17, 1)]
    | 92 => [(.read, reg s .x17, 1)]
    | 106 => [(.write, reg s .x12, 8)]
    | 120 => [(.read, reg s .x2 + 88, 8)]
    | 122 => [(.read, reg s .x2 + 80, 8)]
    | 138 => [(.read, reg s .x7, 1)]
    | 170 => [(.read, reg s .x9 + 104, 8)]
    | 178 => [(.read, reg s .x9 + 224, 8)]
    | 180 => [(.read, reg s .x9 + 216, 8)]
    | 190 => [(.read, reg s .x9 + 136, 8)]
    | 192 => [(.read, reg s .x9 + 192, 8)]
    | 234 => [(.read, reg s .x9 + 72, 8)]
    | 244 => [(.write, reg s .x9 + 72, 8)]
    | 258 => [(.read, reg s .x9 + 160, 8)]
    | 262 => [(.write, reg s .x10, 8)]
    | 266 => [(.read, reg s .x9 + 168, 8)]
    | 270 => [(.write, reg s .x10 + 8, 8)]
    | 274 => [(.read, reg s .x9 + 176, 8)]
    | 278 => [(.write, reg s .x10 + 16, 8)]
    | 282 => [(.read, reg s .x9 + 184, 8)]
    | 286 => [(.write, reg s .x10 + 24, 8)]
    | 290 => [(.read, reg s .x9 + 192, 8)]
    | 294 => [(.write, reg s .x10 + 32, 8)]
    | 298 => [(.read, reg s .x9 + 200, 8)]
    | 302 => [(.write, reg s .x10 + 40, 8)]
    | 306 => [(.read, reg s .x9 + 208, 8)]
    | 310 => [(.write, reg s .x10 + 48, 8)]
    | 342 => [(.write, reg s .x9 + 192, 8)]
    | 368 => [(.write, reg s .x10, 8)]
    | 370 => [(.write, reg s .x10 + 8, 8)]
    | 374 => [(.write, reg s .x10 + 16, 8)]
    | 378 => [(.write, reg s .x10 + 24, 8)]
    | 382 => [(.write, reg s .x10 + 32, 8)]
    | 394 => [(.read, reg s .x7, 1)]
    | 402 => [(.write, reg s .x7, 1)]
    | 426 => [(.read, reg s .x7, 1)]
    | 434 => [(.write, reg s .x7, 1)]
    | 444 => [(.write, reg s .x9 + 216, 8)]
    | 446 => [(.write, reg s .x9 + 224, 8)]
    | 458 => [(.write, reg s .x19, 8)]
    | 462 => [(.write, reg s .x19 + 8, 8)]
    | 472 => [(.read, reg s .x2, 8)]
    | 474 => [(.read, reg s .x2 + 8, 8)]
    | 476 => [(.read, reg s .x2 + 16, 8)]
    | 478 => [(.read, reg s .x2 + 24, 8)]
    | 480 => [(.read, reg s .x2 + 32, 8)]
    | 482 => [(.read, reg s .x2 + 40, 8)]
    | 484 => [(.read, reg s .x2 + 48, 8)]
    | 486 => [(.read, reg s .x2 + 56, 8)]
    | 488 => [(.read, reg s .x2 + 64, 8)]
    | 490 => [(.read, reg s .x2 + 72, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_AND (dst, src) => execute_C_AND dst src
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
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

end Quic.FrameNewCid.RISCV64
