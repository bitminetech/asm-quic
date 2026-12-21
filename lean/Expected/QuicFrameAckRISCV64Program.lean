import Expected.QuicFrameAckLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.FrameAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered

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
    | 32 => [(.read, reg s .x11, 8)]
    | 36 => [(.read, reg s .x11 + 8, 8)]
    | 40 => [(.read, reg s .x11 + 16, 8)]
    | 44 => [(.write, reg s .x26 + 96, 8)]
    | 48 => [(.write, reg s .x26 + 104, 8)]
    | 52 => [(.read, reg s .x11 + 32, 8)]
    | 58 => [(.write, reg s .x2 + 224, 8)]
    | 60 => [(.write, reg s .x2 + 232, 8)]
    | 84 => [(.read, reg s .x2 + 232, 8)]
    | 86 => [(.read, reg s .x26 + 88, 8)]
    | 94 => [(.write, reg s .x2 + 176, 8)]
    | 104 => [(.read, reg s .x2 + 184, 8)]
    | 108 => [(.read, reg s .x10 + 8, 8)]
    | 112 => [(.read, reg s .x26 + 64, 8)]
    | 120 => [(.read, reg s .x26 + 80, 8)]
    | 124 => [(.read, reg s .x26 + 72, 8)]
    | 132 => [(.read, reg s .x31 + 41, 8)]
    | 150 => [(.write, reg s .x26 + 88, 8)]
    | 162 => [(.write, reg s .x2 + 144, 8)]
    | 176 => [(.write, reg s .x2 + 120, 8)]
    | 186 => [(.read, reg s .x16, 1)]
    | 194 => [(.write, reg s .x17, 1)]
    | 220 => [(.read, reg s .x2 + 128, 8)]
    | 222 => [(.read, reg s .x2 + 136, 8)]
    | 224 => [(.read, reg s .x2 + 144, 8)]
    | 240 => [(.read, reg s .x26 + 64, 8)]
    | 252 => [(.write, reg s .x21, 8)]
    | 256 => [(.write, reg s .x21 + 8, 8)]
    | 274 => [(.write, reg s .x2 + 160, 8)]
    | 288 => [(.write, reg s .x2 + 128, 8)]
    | 298 => [(.read, reg s .x16, 1)]
    | 306 => [(.write, reg s .x17, 1)]
    | 332 => [(.read, reg s .x2 + 152, 8)]
    | 334 => [(.read, reg s .x2 + 160, 8)]
    | 346 => [(.read, reg s .x2 + 136, 8)]
    | 348 => [(.read, reg s .x2 + 144, 8)]
    | 384 => [(.write, reg s .x29, 8)]
    | 388 => [(.write, reg s .x29 + 8, 8)]
    | 398 => [(.read, reg s .x26 + 96, 8)]
    | 408 => [(.read, reg s .x2 + 232, 8)]
    | 418 => [(.write, reg s .x2 + 112, 8)]
    | 420 => [(.write, reg s .x2 + 120, 8)]
    | 432 => [(.read, reg s .x2 + 232, 8)]
    | 434 => [(.read, reg s .x2 + 152, 8)]
    | 444 => [(.write, reg s .x11, 8)]
    | 448 => [(.write, reg s .x11 + 8, 8)]
    | 452 => [(.write, reg s .x11 + 16, 8)]
    | 456 => [(.read, reg s .x26 + 88, 8)]
    | 460 => [(.write, reg s .x11 + 24, 8)]
    | 482 => [(.read, reg s .x2 + 232, 8)]
    | 494 => [(.read, reg s .x2 + 224, 8)]
    | 496 => [(.write, reg s .x6, 8)]
    | 500 => [(.write, reg s .x6 + 8, 8)]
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

end Quic.FrameAck.RISCV64
