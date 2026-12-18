import Expected.QuicCertExtsLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.CertExts.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered

def halfword (off : Nat) : BitVec 16 :=
  let text := fetchImage .linuxRV
  text[off + 1]!.toBitVec ++ text[off]!.toBitVec

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (halfword off) then 4 else 2

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, fetchWidth pc off, match off with
    | 4 => [(.write, reg s .x2, 8)]
    | 6 => [(.write, reg s .x2 + 8, 8)]
    | 8 => [(.write, reg s .x2 + 16, 8)]
    | 10 => [(.write, reg s .x2 + 24, 8)]
    | 12 => [(.write, reg s .x2 + 32, 8)]
    | 14 => [(.write, reg s .x2 + 40, 8)]
    | 16 => [(.write, reg s .x2 + 48, 8)]
    | 18 => [(.write, reg s .x2 + 56, 8)]
    | 20 => [(.write, reg s .x2 + 64, 8)]
    | 22 => [(.write, reg s .x2 + 72, 8)]
    | 24 => [(.write, reg s .x2 + 80, 8)]
    | 26 => [(.write, reg s .x2 + 88, 8)]
    | 28 => [(.write, reg s .x2 + 96, 8)]
    | 34 => [(.read, reg s .x11, 8)]
    | 38 => [(.read, reg s .x11 + 8, 8)]
    | 42 => [(.write, reg s .x2 + 152, 8)]
    | 44 => [(.write, reg s .x2 + 160, 8)]
    | 46 => [(.write, reg s .x2 + 168, 8)]
    | 58 => [(.write, reg s .x2 + 112, 8)]
    | 60 => [(.write, reg s .x2 + 120, 8)]
    | 76 => [(.read, reg s .x2 + 128, 8)]
    | 78 => [(.read, reg s .x2 + 136, 8)]
    | 80 => [(.read, reg s .x2 + 144, 8)]
    | 108 => [(.write, reg s .x2 + 112, 8)]
    | 110 => [(.write, reg s .x2 + 120, 8)]
    | 126 => [(.read, reg s .x2 + 128, 8)]
    | 128 => [(.read, reg s .x2 + 136, 8)]
    | 130 => [(.read, reg s .x2 + 144, 8)]
    | 152 => [(.write, reg s .x2 + 112, 8)]
    | 154 => [(.write, reg s .x2 + 120, 8)]
    | 170 => [(.read, reg s .x2 + 128, 8)]
    | 172 => [(.read, reg s .x2 + 136, 8)]
    | 174 => [(.read, reg s .x2 + 144, 8)]
    | 208 => [(.read, reg s .x7, 1)]
    | 252 => [(.read, reg s .x5, 2)]
    | 256 => [(.read, reg s .x5 + 2, 2)]
    | 282 => [(.read, reg s .x29, 1)]
    | 286 => [(.read, reg s .x30, 1)]
    | 308 => [(.write, reg s .x2 + 112, 8)]
    | 310 => [(.write, reg s .x2 + 120, 8)]
    | 324 => [(.read, reg s .x2 + 128, 8)]
    | 326 => [(.read, reg s .x2 + 136, 8)]
    | 328 => [(.read, reg s .x2 + 144, 8)]
    | 352 => [(.read, reg s .x6, 1)]
    | 372 => [(.write, reg s .x2 + 112, 8)]
    | 374 => [(.write, reg s .x2 + 120, 8)]
    | 388 => [(.read, reg s .x2 + 128, 8)]
    | 390 => [(.read, reg s .x2 + 136, 8)]
    | 392 => [(.read, reg s .x2 + 144, 8)]
    | 408 => [(.write, reg s .x22, 2)]
    | 412 => [(.write, reg s .x22 + 2, 2)]
    | 452 => [(.read, reg s .x5, 1)]
    | 464 => [(.read, reg s .x5 + 1, 1)]
    | 474 => [(.read, reg s .x2 + 152, 8)]
    | 484 => [(.write, reg s .x2 + 160, 8)]
    | 486 => [(.write, reg s .x2 + 168, 8)]
    | 504 => [(.read, reg s .x5, 1)]
    | 508 => [(.read, reg s .x5 + 1, 1)]
    | 512 => [(.read, reg s .x5 + 2, 1)]
    | 516 => [(.write, reg s .x2 + 176, 1)]
    | 520 => [(.write, reg s .x2 + 177, 1)]
    | 524 => [(.write, reg s .x2 + 178, 1)]
    | 528 => [(.write, reg s .x2 + 184, 8)]
    | 542 => [(.read, reg s .x2 + 192, 8)]
    | 552 => [(.read, reg s .x2 + 160, 8)]
    | 554 => [(.read, reg s .x2 + 168, 8)]
    | 568 => [(.write, reg s .x21, 8)]
    | 572 => [(.write, reg s .x21 + 8, 8)]
    | 576 => [(.write, reg s .x21 + 16, 8)]
    | 582 => [(.read, reg s .x2, 8)]
    | 584 => [(.read, reg s .x2 + 8, 8)]
    | 586 => [(.read, reg s .x2 + 16, 8)]
    | 588 => [(.read, reg s .x2 + 24, 8)]
    | 590 => [(.read, reg s .x2 + 32, 8)]
    | 592 => [(.read, reg s .x2 + 40, 8)]
    | 594 => [(.read, reg s .x2 + 48, 8)]
    | 596 => [(.read, reg s .x2 + 56, 8)]
    | 598 => [(.read, reg s .x2 + 64, 8)]
    | 600 => [(.read, reg s .x2 + 72, 8)]
    | 602 => [(.read, reg s .x2 + 80, 8)]
    | 604 => [(.read, reg s .x2 + 88, 8)]
    | 606 => [(.read, reg s .x2 + 96, 8)]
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
  | .DIV (rhs, lhs, dst, unsigned) => execute_DIV rhs lhs dst unsigned
  | .REM (rhs, lhs, dst, unsigned) => execute_REM rhs lhs dst unsigned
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

end Quic.CertExts.RISCV64
