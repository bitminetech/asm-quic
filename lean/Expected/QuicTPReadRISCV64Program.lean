import Expected.QuicTPReadLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.TPRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered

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
    | 34 => [(.write, reg s .x2 + 176, 8)]
    | 40 => [(.write, reg s .x2 + 184, 8)]
    | 42 => [(.write, reg s .x2 + 192, 8)]
    | 44 => [(.write, reg s .x2 + 200, 8)]
    | 46 => [(.write, reg s .x2 + 208, 8)]
    | 48 => [(.write, reg s .x2 + 216, 8)]
    | 52 => [(.write, reg s .x2 + 224, 8)]
    | 60 => [(.write, reg s .x2 + 232, 8)]
    | 64 => [(.write, reg s .x2 + 240, 8)]
    | 78 => [(.write, reg s .x2 + 144, 8)]
    | 92 => [(.write, reg s .x2 + 120, 8)]
    | 102 => [(.read, reg s .x16, 1)]
    | 110 => [(.write, reg s .x17, 1)]
    | 136 => [(.read, reg s .x2 + 128, 8)]
    | 138 => [(.read, reg s .x2 + 136, 8)]
    | 140 => [(.read, reg s .x2 + 144, 8)]
    | 162 => [(.write, reg s .x2 + 144, 8)]
    | 176 => [(.write, reg s .x2 + 120, 8)]
    | 186 => [(.read, reg s .x16, 1)]
    | 194 => [(.write, reg s .x17, 1)]
    | 220 => [(.read, reg s .x2 + 128, 8)]
    | 222 => [(.read, reg s .x2 + 136, 8)]
    | 224 => [(.read, reg s .x2 + 144, 8)]
    | 320 => [(.write, reg s .x2 + 144, 8)]
    | 334 => [(.write, reg s .x2 + 120, 8)]
    | 344 => [(.read, reg s .x16, 1)]
    | 352 => [(.write, reg s .x17, 1)]
    | 378 => [(.read, reg s .x2 + 128, 8)]
    | 380 => [(.read, reg s .x2 + 136, 8)]
    | 382 => [(.read, reg s .x2 + 144, 8)]
    | 402 => [(.write, reg s .x2 + 176, 8)]
    | 420 => [(.write, reg s .x2 + 184, 8)]
    | 430 => [(.write, reg s .x2 + 192, 8)]
    | 440 => [(.write, reg s .x2 + 200, 8)]
    | 450 => [(.write, reg s .x2 + 208, 8)]
    | 468 => [(.write, reg s .x2 + 216, 8)]
    | 500 => [(.write, reg s .x2 + 224, 8)]
    | 524 => [(.write, reg s .x2 + 232, 8)]
    | 540 => [(.write, reg s .x2 + 240, 8)]
    | 544 => [(.read, reg s .x9 + 16, 8)]
    | 568 => [(.read, reg s .x5, 1)]
    | 572 => [(.write, reg s .x6, 1)]
    | 586 => [(.write, reg s .x2 + 160, 8)]
    | 600 => [(.write, reg s .x2 + 112, 8)]
    | 602 => [(.write, reg s .x2 + 120, 8)]
    | 604 => [(.write, reg s .x2 + 128, 8)]
    | 606 => [(.write, reg s .x2 + 136, 8)]
    | 608 => [(.read, reg s .x2 + 168, 8)]
    | 616 => [(.read, reg s .x9 + 16, 8)]
    | 636 => [(.write, reg s .x2 + 160, 8)]
    | 640 => [(.write, reg s .x2 + 168, 8)]
    | 656 => [(.read, reg s .x2 + 168, 8)]
    | 660 => [(.read, reg s .x2 + 160, 8)]
    | 676 => [(.read, reg s .x11, 8)]
    | 678 => [(.write, reg s .x10, 8)]
    | 690 => [(.read, reg s .x11, 1)]
    | 694 => [(.write, reg s .x10, 1)]
    | 714 => [(.read, reg s .x9 + 16, 8)]
    | 740 => [(.read, reg s .x5, 1)]
    | 744 => [(.write, reg s .x6, 1)]
    | 758 => [(.write, reg s .x2 + 160, 8)]
    | 772 => [(.write, reg s .x2 + 112, 8)]
    | 774 => [(.write, reg s .x2 + 120, 8)]
    | 776 => [(.write, reg s .x2 + 128, 8)]
    | 778 => [(.write, reg s .x2 + 136, 8)]
    | 780 => [(.read, reg s .x2 + 168, 8)]
    | 788 => [(.read, reg s .x9 + 16, 8)]
    | 796 => [(.read, reg s .x9 + 72, 8)]
    | 828 => [(.read, reg s .x5, 1)]
    | 832 => [(.write, reg s .x6, 1)]
    | 846 => [(.write, reg s .x2 + 160, 8)]
    | 860 => [(.write, reg s .x2 + 112, 8)]
    | 862 => [(.write, reg s .x2 + 120, 8)]
    | 864 => [(.write, reg s .x2 + 128, 8)]
    | 866 => [(.write, reg s .x2 + 136, 8)]
    | 868 => [(.read, reg s .x2 + 168, 8)]
    | 886 => [(.read, reg s .x9 + 16, 8)]
    | 902 => [(.read, reg s .x9 + 72, 8)]
    | 932 => [(.read, reg s .x2 + 176, 8)]
    | 934 => [(.write, reg s .x5, 8)]
    | 938 => [(.read, reg s .x2 + 184, 8)]
    | 940 => [(.write, reg s .x5 + 8, 8)]
    | 944 => [(.read, reg s .x2 + 192, 8)]
    | 946 => [(.write, reg s .x5 + 16, 8)]
    | 950 => [(.read, reg s .x2 + 200, 8)]
    | 952 => [(.write, reg s .x5 + 24, 8)]
    | 956 => [(.read, reg s .x2 + 208, 8)]
    | 958 => [(.write, reg s .x5 + 32, 8)]
    | 962 => [(.read, reg s .x2 + 216, 8)]
    | 964 => [(.write, reg s .x5 + 40, 8)]
    | 968 => [(.read, reg s .x2 + 224, 8)]
    | 970 => [(.write, reg s .x5 + 48, 8)]
    | 974 => [(.read, reg s .x2 + 232, 8)]
    | 976 => [(.write, reg s .x5 + 56, 8)]
    | 980 => [(.read, reg s .x2 + 240, 8)]
    | 982 => [(.write, reg s .x5 + 64, 8)]
    | 994 => [(.read, reg s .x2 + 248, 8)]
    | 996 => [(.read, reg s .x2 + 256, 8)]
    | 998 => [(.write, reg s .x9 + 144, 8)]
    | 1002 => [(.write, reg s .x9 + 152, 8)]
    | 1006 => [(.read, reg s .x9 + 72, 8)]
    | 1016 => [(.write, reg s .x9 + 72, 8)]
    | 1024 => [(.read, reg s .x31 + 9, 8)]
    | 1032 => [(.read, reg s .x31 + 65, 8)]
    | 1046 => [(.write, reg s .x31 + 65, 8)]
    | 1056 => [(.read, reg s .x2, 8)]
    | 1058 => [(.read, reg s .x2 + 8, 8)]
    | 1060 => [(.read, reg s .x2 + 16, 8)]
    | 1062 => [(.read, reg s .x2 + 24, 8)]
    | 1064 => [(.read, reg s .x2 + 32, 8)]
    | 1066 => [(.read, reg s .x2 + 40, 8)]
    | 1068 => [(.read, reg s .x2 + 48, 8)]
    | 1070 => [(.read, reg s .x2 + 56, 8)]
    | 1072 => [(.read, reg s .x2 + 64, 8)]
    | 1074 => [(.read, reg s .x2 + 72, 8)]
    | 1076 => [(.read, reg s .x2 + 80, 8)]
    | 1078 => [(.read, reg s .x2 + 88, 8)]
    | 1080 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.TPRead.RISCV64
