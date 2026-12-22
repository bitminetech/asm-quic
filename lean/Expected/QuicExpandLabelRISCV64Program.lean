import Models.QuicCopyRISCV64
import Expected.QuicExpandLabelLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.ExpandLabel.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.ExpandLabel.Registered

def copyOff : Nat := 2^64 - 2160
def hmacOff : Nat := 63696

def sites := rvSites ++ Quic.Copy.RISCV64.sites.map (copyOff + ·)

def validBytes (off n : Nat) := off+n ≤ 554 ∨ (copyOff ≤ off ∧ off+n ≤ copyOff+52)

def codeByte (i : Nat) : BitVec 8 :=
  if i < 554 then (fetchImage .linuxRV)[i]!.toBitVec
  else Quic.Copy.RISCV64.imageBytes[i-copyOff]!

def halfword (off : Nat) : BitVec 16 := codeByte (off+1) ++ codeByte off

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
    | 48 => [(.write, reg s .x2 + 128, 8)]
    | 54 => [(.write, reg s .x2 + 112, 8)]
    | 58 => [(.write, reg s .x2 + 120, 8)]
    | 68 => [(.write, reg s .x2 + 576, 8)]
    | 74 => [(.write, reg s .x2 + 584, 8)]
    | 92 => [(.read, reg s .x2 + 584, 8)]
    | 98 => [(.read, reg s .x2 + 576, 8)]
    | 116 => [(.read, reg s .x11, 8)]
    | 118 => [(.write, reg s .x10, 8)]
    | 130 => [(.read, reg s .x11, 1)]
    | 134 => [(.write, reg s .x10, 1)]
    | 154 => [(.write, reg s .x24, 1)]
    | 158 => [(.write, reg s .x24 + 1, 1)]
    | 166 => [(.write, reg s .x24 + 2, 1)]
    | 174 => [(.write, reg s .x24 + 3, 1)]
    | 182 => [(.write, reg s .x24 + 4, 1)]
    | 190 => [(.write, reg s .x24 + 5, 1)]
    | 198 => [(.write, reg s .x24 + 6, 1)]
    | 206 => [(.write, reg s .x24 + 7, 1)]
    | 214 => [(.write, reg s .x24 + 8, 1)]
    | 226 => [(.write, reg s .x2 + 576, 8)]
    | 232 => [(.write, reg s .x2 + 584, 8)]
    | 250 => [(.read, reg s .x2 + 584, 8)]
    | 256 => [(.read, reg s .x2 + 576, 8)]
    | 274 => [(.read, reg s .x11, 8)]
    | 276 => [(.write, reg s .x10, 8)]
    | 288 => [(.read, reg s .x11, 1)]
    | 292 => [(.write, reg s .x10, 1)]
    | 304 => [(.write, reg s .x10, 1)]
    | 314 => [(.write, reg s .x2 + 576, 8)]
    | 320 => [(.write, reg s .x2 + 584, 8)]
    | 338 => [(.read, reg s .x2 + 584, 8)]
    | 344 => [(.read, reg s .x2 + 576, 8)]
    | 362 => [(.read, reg s .x11, 8)]
    | 364 => [(.write, reg s .x10, 8)]
    | 376 => [(.read, reg s .x11, 1)]
    | 380 => [(.write, reg s .x10, 1)]
    | 396 => [(.write, reg s .x2 + 184, 8)]
    | 402 => [(.write, reg s .x2 + 168, 8)]
    | 406 => [(.write, reg s .x2 + 176, 8)]
    | 408 => [(.write, reg s .x2 + 272, 8)]
    | 414 => [(.write, reg s .x2 + 280, 8)]
    | 420 => [(.write, reg s .x2 + 488, 8)]
    | 442 => [(.write, reg s .x2 + 576, 8)]
    | 448 => [(.write, reg s .x2 + 584, 8)]
    | 466 => [(.read, reg s .x2 + 584, 8)]
    | 472 => [(.read, reg s .x2 + 576, 8)]
    | 490 => [(.read, reg s .x11, 8)]
    | 492 => [(.write, reg s .x10, 8)]
    | 504 => [(.read, reg s .x11, 1)]
    | 508 => [(.write, reg s .x10, 1)]
    | 520 => [(.read, reg s .x2, 8)]
    | 522 => [(.read, reg s .x2 + 8, 8)]
    | 524 => [(.read, reg s .x2 + 16, 8)]
    | 526 => [(.read, reg s .x2 + 24, 8)]
    | 528 => [(.read, reg s .x2 + 32, 8)]
    | 530 => [(.read, reg s .x2 + 40, 8)]
    | 532 => [(.read, reg s .x2 + 48, 8)]
    | 534 => [(.read, reg s .x2 + 56, 8)]
    | 536 => [(.read, reg s .x2 + 64, 8)]
    | 538 => [(.read, reg s .x2 + 72, 8)]
    | 540 => [(.read, reg s .x2 + 80, 8)]
    | 542 => [(.read, reg s .x2 + 88, 8)]
    | 544 => [(.read, reg s .x2 + 96, 8)]
    | _ =>
      if off = copyOff then [(.read, reg s .x12, 8)]
      else if off = copyOff+16 then [(.read, reg s .x11, 8)]
      else if off = copyOff+18 then [(.write, reg s .x10, 8)]
      else if off = copyOff+30 then [(.read, reg s .x11, 1)]
      else if off = copyOff+34 then [(.write, reg s .x10, 1)]
      else []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_OR (dst, src) => execute_C_OR dst src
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

def retireWrapper : SailM Bool :=
  retireFetched executeLeaf

end Quic.ExpandLabel.RISCV64
