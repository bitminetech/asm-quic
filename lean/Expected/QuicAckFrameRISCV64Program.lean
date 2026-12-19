import Expected.QuicAckFrameLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.AckFrame.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered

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
    | 32 => [(.read, reg s .x11, 8)]
    | 52 => [(.read, reg s .x10 + 72, 8)]
    | 76 => [(.write, reg s .x10, 1)]
    | 82 => [(.read, reg s .x19 + 8, 8)]
    | 86 => [(.write, reg s .x2 + 112, 8)]
    | 90 => [(.write, reg s .x2 + 120, 8)]
    | 92 => [(.write, reg s .x2 + 144, 8)]
    | 108 => [(.read, reg s .x2 + 144, 8)]
    | 112 => [(.read, reg s .x2 + 128, 8)]
    | 128 => [(.read, reg s .x11, 8)]
    | 130 => [(.write, reg s .x10, 8)]
    | 142 => [(.read, reg s .x11, 1)]
    | 146 => [(.write, reg s .x10, 1)]
    | 160 => [(.read, reg s .x18 + 16, 8)]
    | 170 => [(.read, reg s .x18 + 8, 8)]
    | 174 => [(.read, reg s .x19 - 48, 8)]
    | 202 => [(.write, reg s .x2 + 112, 8)]
    | 206 => [(.write, reg s .x2 + 120, 8)]
    | 208 => [(.write, reg s .x2 + 144, 8)]
    | 224 => [(.read, reg s .x2 + 144, 8)]
    | 228 => [(.read, reg s .x2 + 128, 8)]
    | 244 => [(.read, reg s .x11, 8)]
    | 246 => [(.write, reg s .x10, 8)]
    | 258 => [(.read, reg s .x11, 1)]
    | 262 => [(.write, reg s .x10, 1)]
    | 276 => [(.write, reg s .x2 + 112, 8)]
    | 280 => [(.write, reg s .x2 + 120, 8)]
    | 282 => [(.write, reg s .x2 + 144, 8)]
    | 298 => [(.read, reg s .x2 + 144, 8)]
    | 302 => [(.read, reg s .x2 + 128, 8)]
    | 318 => [(.read, reg s .x11, 8)]
    | 320 => [(.write, reg s .x10, 8)]
    | 332 => [(.read, reg s .x11, 1)]
    | 336 => [(.write, reg s .x10, 1)]
    | 348 => [(.read, reg s .x19, 8)]
    | 352 => [(.read, reg s .x19 + 8, 8)]
    | 360 => [(.write, reg s .x2 + 112, 8)]
    | 364 => [(.write, reg s .x2 + 120, 8)]
    | 366 => [(.write, reg s .x2 + 144, 8)]
    | 382 => [(.read, reg s .x2 + 144, 8)]
    | 386 => [(.read, reg s .x2 + 128, 8)]
    | 402 => [(.read, reg s .x11, 8)]
    | 404 => [(.write, reg s .x10, 8)]
    | 416 => [(.read, reg s .x11, 1)]
    | 420 => [(.write, reg s .x10, 1)]
    | 436 => [(.read, reg s .x19, 8)]
    | 442 => [(.read, reg s .x19, 8)]
    | 446 => [(.read, reg s .x19 + 8, 8)]
    | 460 => [(.write, reg s .x2 + 112, 8)]
    | 464 => [(.write, reg s .x2 + 120, 8)]
    | 466 => [(.write, reg s .x2 + 144, 8)]
    | 482 => [(.read, reg s .x2 + 144, 8)]
    | 486 => [(.read, reg s .x2 + 128, 8)]
    | 502 => [(.read, reg s .x11, 8)]
    | 504 => [(.write, reg s .x10, 8)]
    | 516 => [(.read, reg s .x11, 1)]
    | 520 => [(.write, reg s .x10, 1)]
    | 534 => [(.write, reg s .x2 + 112, 8)]
    | 538 => [(.write, reg s .x2 + 120, 8)]
    | 540 => [(.write, reg s .x2 + 144, 8)]
    | 556 => [(.read, reg s .x2 + 144, 8)]
    | 560 => [(.read, reg s .x2 + 128, 8)]
    | 576 => [(.read, reg s .x11, 8)]
    | 578 => [(.write, reg s .x10, 8)]
    | 590 => [(.read, reg s .x11, 1)]
    | 594 => [(.write, reg s .x10, 1)]
    | 616 => [(.write, reg s .x20, 8)]
    | 622 => [(.read, reg s .x2, 8)]
    | 624 => [(.read, reg s .x2 + 8, 8)]
    | 626 => [(.read, reg s .x2 + 16, 8)]
    | 628 => [(.read, reg s .x2 + 24, 8)]
    | 630 => [(.read, reg s .x2 + 32, 8)]
    | 632 => [(.read, reg s .x2 + 40, 8)]
    | 634 => [(.read, reg s .x2 + 48, 8)]
    | 636 => [(.read, reg s .x2 + 56, 8)]
    | 638 => [(.read, reg s .x2 + 64, 8)]
    | 640 => [(.read, reg s .x2 + 72, 8)]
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

end Quic.AckFrame.RISCV64
