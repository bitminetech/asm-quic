import Expected.QuicStreamTellLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.StreamTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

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
    | 34 => [(.read, reg s .x11, 8)]
    | 38 => [(.read, reg s .x11 + 8, 8)]
    | 44 => [(.read, reg s .x11 + 16, 8)]
    | 48 => [(.write, reg s .x2 + 136, 8)]
    | 50 => [(.read, reg s .x18 + 48, 8)]
    | 62 => [(.read, reg s .x18 + 32, 8)]
    | 72 => [(.read, reg s .x18 + 48, 8)]
    | 94 => [(.read, reg s .x2 + 112, 8)]
    | 110 => [(.write, reg s .x2 + 144, 8)]
    | 112 => [(.write, reg s .x2 + 152, 8)]
    | 128 => [(.read, reg s .x2 + 160, 8)]
    | 158 => [(.read, reg s .x18 + 40, 8)]
    | 162 => [(.write, reg s .x19 + 32, 8)]
    | 166 => [(.read, reg s .x18 + 48, 8)]
    | 174 => [(.write, reg s .x18 + 48, 8)]
    | 178 => [(.read, reg s .x18 + 48, 8)]
    | 190 => [(.read, reg s .x18 + 304, 8)]
    | 202 => [(.read, reg s .x20 + 8, 8)]
    | 206 => [(.read, reg s .x18 + 312, 8)]
    | 224 => [(.read, reg s .x2 + 112, 8)]
    | 240 => [(.read, reg s .x20 + 16, 8)]
    | 258 => [(.write, reg s .x2 + 144, 8)]
    | 260 => [(.write, reg s .x2 + 152, 8)]
    | 276 => [(.read, reg s .x2 + 160, 8)]
    | 294 => [(.write, reg s .x23 + 24, 8)]
    | 306 => [(.write, reg s .x2 + 112, 8)]
    | 314 => [(.read, reg s .x18 + 312, 8)]
    | 320 => [(.write, reg s .x18 + 312, 8)]
    | 328 => [(.read, reg s .x31 + 97, 8)]
    | 338 => [(.write, reg s .x31 + 97, 8)]
    | 342 => [(.read, reg s .x20 + 16, 8)]
    | 350 => [(.read, reg s .x20, 8)]
    | 354 => [(.write, reg s .x18 + 304, 8)]
    | 360 => [(.write, reg s .x2 + 128, 8)]
    | 376 => [(.write, reg s .x20 + 16, 8)]
    | 380 => [(.read, reg s .x20 + 8, 8)]
    | 386 => [(.write, reg s .x20 + 8, 8)]
    | 400 => [(.read, reg s .x11, 1)]
    | 404 => [(.write, reg s .x10, 1)]
    | 418 => [(.read, reg s .x18 + 48, 8)]
    | 438 => [(.read, reg s .x18 + 328, 8)]
    | 442 => [(.read, reg s .x18 + 312, 8)]
    | 460 => [(.read, reg s .x2 + 112, 8)]
    | 472 => [(.write, reg s .x2 + 144, 8)]
    | 474 => [(.write, reg s .x2 + 152, 8)]
    | 490 => [(.read, reg s .x2 + 160, 8)]
    | 508 => [(.read, reg s .x18 + 48, 8)]
    | 522 => [(.write, reg s .x18 + 48, 8)]
    | 526 => [(.read, reg s .x18 + 48, 8)]
    | 548 => [(.read, reg s .x2 + 112, 8)]
    | 564 => [(.write, reg s .x2 + 144, 8)]
    | 566 => [(.write, reg s .x2 + 152, 8)]
    | 582 => [(.read, reg s .x2 + 160, 8)]
    | 600 => [(.read, reg s .x18 + 56, 8)]
    | 604 => [(.write, reg s .x19 + 24, 8)]
    | 608 => [(.read, reg s .x18 + 48, 8)]
    | 622 => [(.write, reg s .x18 + 48, 8)]
    | 626 => [(.read, reg s .x18 + 112, 8)]
    | 630 => [(.read, reg s .x18 + 344, 8)]
    | 648 => [(.read, reg s .x2 + 112, 8)]
    | 664 => [(.write, reg s .x2 + 144, 8)]
    | 666 => [(.write, reg s .x2 + 152, 8)]
    | 680 => [(.read, reg s .x2 + 160, 8)]
    | 698 => [(.read, reg s .x18 + 112, 8)]
    | 702 => [(.read, reg s .x18 + 344, 8)]
    | 710 => [(.write, reg s .x19 + 24, 8)]
    | 714 => [(.write, reg s .x18 + 344, 8)]
    | 730 => [(.read, reg s .x18 + 48, 8)]
    | 782 => [(.read, reg s .x31 + 129, 8)]
    | 792 => [(.write, reg s .x31 + 129, 8)]
    | 796 => [(.read, reg s .x25 + 136, 8)]
    | 816 => [(.read, reg s .x31 + 121, 8)]
    | 828 => [(.write, reg s .x31 + 121, 8)]
    | 832 => [(.read, reg s .x9 + 72, 8)]
    | 840 => [(.write, reg s .x9 + 72, 8)]
    | 848 => [(.write, reg s .x2 + 112, 8)]
    | 864 => [(.write, reg s .x24, 8)]
    | 870 => [(.read, reg s .x2, 8)]
    | 872 => [(.read, reg s .x2 + 8, 8)]
    | 874 => [(.read, reg s .x2 + 16, 8)]
    | 876 => [(.read, reg s .x2 + 24, 8)]
    | 878 => [(.read, reg s .x2 + 32, 8)]
    | 880 => [(.read, reg s .x2 + 40, 8)]
    | 882 => [(.read, reg s .x2 + 48, 8)]
    | 884 => [(.read, reg s .x2 + 56, 8)]
    | 886 => [(.read, reg s .x2 + 64, 8)]
    | 888 => [(.read, reg s .x2 + 72, 8)]
    | 890 => [(.read, reg s .x2 + 80, 8)]
    | 892 => [(.read, reg s .x2 + 88, 8)]
    | 894 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.StreamTell.RISCV64
