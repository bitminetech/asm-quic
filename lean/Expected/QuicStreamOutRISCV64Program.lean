import Expected.QuicStreamOutLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.StreamOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered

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
    | 38 => [(.read, reg s .x11, 8)]
    | 46 => [(.read, reg s .x11 + 8, 8)]
    | 50 => [(.read, reg s .x11 + 32, 8)]
    | 58 => [(.read, reg s .x11 + 24, 8)]
    | 68 => [(.write, reg s .x2 + 112, 8)]
    | 82 => [(.read, reg s .x2 + 120, 8)]
    | 86 => [(.write, reg s .x2 + 120, 8)]
    | 88 => [(.read, reg s .x18 + 48, 8)]
    | 112 => [(.write, reg s .x2 + 160, 8)]
    | 130 => [(.read, reg s .x2 + 168, 8)]
    | 136 => [(.write, reg s .x19, 1)]
    | 142 => [(.read, reg s .x18 + 32, 8)]
    | 146 => [(.write, reg s .x2 + 112, 8)]
    | 158 => [(.read, reg s .x2 + 128, 8)]
    | 162 => [(.read, reg s .x12, 1)]
    | 166 => [(.write, reg s .x19, 1)]
    | 178 => [(.read, reg s .x18 + 64, 8)]
    | 182 => [(.write, reg s .x2 + 112, 8)]
    | 194 => [(.read, reg s .x2 + 128, 8)]
    | 198 => [(.read, reg s .x12, 1)]
    | 202 => [(.write, reg s .x19, 1)]
    | 214 => [(.read, reg s .x18 + 104, 8)]
    | 218 => [(.write, reg s .x2 + 112, 8)]
    | 230 => [(.read, reg s .x2 + 128, 8)]
    | 234 => [(.read, reg s .x12, 1)]
    | 238 => [(.write, reg s .x19, 1)]
    | 250 => [(.read, reg s .x18 + 48, 8)]
    | 258 => [(.write, reg s .x18 + 48, 8)]
    | 264 => [(.write, reg s .x2 + 144, 8)]
    | 266 => [(.write, reg s .x2 + 152, 8)]
    | 290 => [(.read, reg s .x18 + 48, 8)]
    | 314 => [(.write, reg s .x2 + 160, 8)]
    | 332 => [(.read, reg s .x2 + 168, 8)]
    | 338 => [(.write, reg s .x19, 1)]
    | 344 => [(.read, reg s .x18 + 32, 8)]
    | 348 => [(.write, reg s .x2 + 112, 8)]
    | 360 => [(.read, reg s .x2 + 128, 8)]
    | 364 => [(.read, reg s .x12, 1)]
    | 368 => [(.write, reg s .x19, 1)]
    | 380 => [(.read, reg s .x18 + 64, 8)]
    | 384 => [(.write, reg s .x2 + 112, 8)]
    | 396 => [(.read, reg s .x2 + 128, 8)]
    | 400 => [(.read, reg s .x12, 1)]
    | 404 => [(.write, reg s .x19, 1)]
    | 416 => [(.read, reg s .x18 + 48, 8)]
    | 424 => [(.write, reg s .x18 + 48, 8)]
    | 430 => [(.write, reg s .x2 + 144, 8)]
    | 432 => [(.write, reg s .x2 + 152, 8)]
    | 456 => [(.read, reg s .x18 + 48, 8)]
    | 492 => [(.write, reg s .x2 + 160, 8)]
    | 510 => [(.read, reg s .x2 + 168, 8)]
    | 516 => [(.write, reg s .x19, 1)]
    | 522 => [(.read, reg s .x18 + 32, 8)]
    | 526 => [(.write, reg s .x2 + 112, 8)]
    | 538 => [(.read, reg s .x2 + 128, 8)]
    | 542 => [(.read, reg s .x12, 1)]
    | 546 => [(.write, reg s .x19, 1)]
    | 558 => [(.read, reg s .x18 + 336, 8)]
    | 562 => [(.write, reg s .x2 + 112, 8)]
    | 574 => [(.read, reg s .x2 + 128, 8)]
    | 578 => [(.read, reg s .x12, 1)]
    | 582 => [(.write, reg s .x19, 1)]
    | 596 => [(.write, reg s .x2 + 144, 8)]
    | 598 => [(.write, reg s .x2 + 152, 8)]
    | 622 => [(.read, reg s .x18 + 48, 8)]
    | 634 => [(.write, reg s .x18 + 48, 8)]
    | 638 => [(.read, reg s .x18 + 48, 8)]
    | 654 => [(.read, reg s .x18 + 128, 8)]
    | 666 => [(.read, reg s .x18 + 136, 8)]
    | 670 => [(.read, reg s .x18 + 144, 8)]
    | 690 => [(.read, reg s .x18 + 136, 8)]
    | 694 => [(.read, reg s .x18 + 144, 8)]
    | 700 => [(.write, reg s .x18 + 136, 8)]
    | 714 => [(.write, reg s .x2 + 112, 8)]
    | 716 => [(.write, reg s .x2 + 120, 8)]
    | 726 => [(.read, reg s .x18 + 48, 8)]
    | 738 => [(.read, reg s .x18 + 104, 8)]
    | 742 => [(.read, reg s .x18 + 96, 8)]
    | 760 => [(.read, reg s .x18 + 48, 8)]
    | 768 => [(.write, reg s .x18 + 48, 8)]
    | 772 => [(.read, reg s .x18 + 104, 8)]
    | 776 => [(.read, reg s .x18 + 96, 8)]
    | 784 => [(.read, reg s .x18 + 120, 8)]
    | 808 => [(.read, reg s .x31 + 65, 8)]
    | 816 => [(.read, reg s .x31 + 73, 8)]
    | 836 => [(.read, reg s .x18 + 48, 8)]
    | 878 => [(.write, reg s .x2 + 112, 8)]
    | 880 => [(.write, reg s .x2 + 120, 8)]
    | 882 => [(.write, reg s .x2 + 128, 8)]
    | 884 => [(.write, reg s .x2 + 136, 8)]
    | 890 => [(.write, reg s .x2 + 144, 8)]
    | 892 => [(.read, reg s .x24, 8)]
    | 896 => [(.write, reg s .x2 + 152, 8)]
    | 902 => [(.write, reg s .x2 + 160, 8)]
    | 908 => [(.write, reg s .x2 + 168, 8)]
    | 930 => [(.read, reg s .x2 + 184, 8)]
    | 936 => [(.read, reg s .x2 + 176, 8)]
    | 948 => [(.read, reg s .x2 + 120, 8)]
    | 950 => [(.read, reg s .x2 + 128, 8)]
    | 952 => [(.read, reg s .x18 + 104, 8)]
    | 958 => [(.write, reg s .x18 + 104, 8)]
    | 966 => [(.read, reg s .x31 + 73, 8)]
    | 976 => [(.write, reg s .x31 + 73, 8)]
    | 986 => [(.read, reg s .x18 + 48, 8)]
    | 994 => [(.write, reg s .x18 + 48, 8)]
    | 1002 => [(.write, reg s .x26, 8)]
    | 1008 => [(.read, reg s .x2, 8)]
    | 1010 => [(.read, reg s .x2 + 8, 8)]
    | 1012 => [(.read, reg s .x2 + 16, 8)]
    | 1014 => [(.read, reg s .x2 + 24, 8)]
    | 1016 => [(.read, reg s .x2 + 32, 8)]
    | 1018 => [(.read, reg s .x2 + 40, 8)]
    | 1020 => [(.read, reg s .x2 + 48, 8)]
    | 1022 => [(.read, reg s .x2 + 56, 8)]
    | 1024 => [(.read, reg s .x2 + 64, 8)]
    | 1026 => [(.read, reg s .x2 + 72, 8)]
    | 1028 => [(.read, reg s .x2 + 80, 8)]
    | 1030 => [(.read, reg s .x2 + 88, 8)]
    | 1032 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.StreamOut.RISCV64
