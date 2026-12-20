import Expected.QuicOnClientHelloLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.OnClientHello.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered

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
    | 50 => [(.write, reg s .x2 + 136, 8)]
    | 52 => [(.read, reg s .x10, 1)]
    | 56 => [(.write, reg s .x2 + 112, 1)]
    | 60 => [(.read, reg s .x10 + 1, 1)]
    | 64 => [(.write, reg s .x2 + 113, 1)]
    | 68 => [(.write, reg s .x2 + 120, 8)]
    | 84 => [(.read, reg s .x2 + 136, 8)]
    | 88 => [(.read, reg s .x2 + 128, 8)]
    | 120 => [(.write, reg s .x2 + 136, 8)]
    | 122 => [(.read, reg s .x10, 1)]
    | 126 => [(.write, reg s .x2 + 112, 1)]
    | 132 => [(.write, reg s .x2 + 120, 8)]
    | 148 => [(.read, reg s .x2 + 136, 8)]
    | 152 => [(.read, reg s .x2 + 128, 8)]
    | 174 => [(.write, reg s .x2 + 136, 8)]
    | 176 => [(.read, reg s .x10, 1)]
    | 180 => [(.write, reg s .x2 + 112, 1)]
    | 184 => [(.read, reg s .x10 + 1, 1)]
    | 188 => [(.write, reg s .x2 + 113, 1)]
    | 192 => [(.write, reg s .x2 + 120, 8)]
    | 208 => [(.read, reg s .x2 + 136, 8)]
    | 212 => [(.read, reg s .x2 + 128, 8)]
    | 244 => [(.write, reg s .x2 + 136, 8)]
    | 246 => [(.read, reg s .x10, 1)]
    | 250 => [(.write, reg s .x2 + 112, 1)]
    | 254 => [(.read, reg s .x10 + 1, 1)]
    | 258 => [(.write, reg s .x2 + 113, 1)]
    | 262 => [(.write, reg s .x2 + 120, 8)]
    | 278 => [(.read, reg s .x2 + 136, 8)]
    | 282 => [(.read, reg s .x2 + 128, 8)]
    | 308 => [(.write, reg s .x2 + 136, 8)]
    | 310 => [(.read, reg s .x10, 1)]
    | 314 => [(.write, reg s .x2 + 112, 1)]
    | 320 => [(.write, reg s .x2 + 120, 8)]
    | 336 => [(.read, reg s .x2 + 136, 8)]
    | 340 => [(.read, reg s .x2 + 128, 8)]
    | 354 => [(.write, reg s .x2 + 136, 8)]
    | 356 => [(.read, reg s .x10, 1)]
    | 360 => [(.write, reg s .x2 + 112, 1)]
    | 366 => [(.write, reg s .x2 + 120, 8)]
    | 382 => [(.read, reg s .x2 + 136, 8)]
    | 386 => [(.read, reg s .x2 + 128, 8)]
    | 408 => [(.write, reg s .x2 + 136, 8)]
    | 410 => [(.read, reg s .x10, 1)]
    | 414 => [(.write, reg s .x2 + 112, 1)]
    | 418 => [(.read, reg s .x10 + 1, 1)]
    | 422 => [(.write, reg s .x2 + 113, 1)]
    | 426 => [(.write, reg s .x2 + 120, 8)]
    | 442 => [(.read, reg s .x2 + 136, 8)]
    | 446 => [(.read, reg s .x2 + 128, 8)]
    | 480 => [(.write, reg s .x2 + 136, 8)]
    | 482 => [(.read, reg s .x10, 1)]
    | 486 => [(.write, reg s .x2 + 112, 1)]
    | 490 => [(.read, reg s .x10 + 1, 1)]
    | 494 => [(.write, reg s .x2 + 113, 1)]
    | 498 => [(.write, reg s .x2 + 120, 8)]
    | 514 => [(.read, reg s .x2 + 136, 8)]
    | 518 => [(.read, reg s .x2 + 128, 8)]
    | 520 => [(.write, reg s .x2 + 144, 8)]
    | 538 => [(.write, reg s .x2 + 136, 8)]
    | 540 => [(.read, reg s .x10, 1)]
    | 544 => [(.write, reg s .x2 + 112, 1)]
    | 548 => [(.read, reg s .x10 + 1, 1)]
    | 552 => [(.write, reg s .x2 + 113, 1)]
    | 556 => [(.write, reg s .x2 + 120, 8)]
    | 572 => [(.read, reg s .x2 + 136, 8)]
    | 576 => [(.read, reg s .x2 + 128, 8)]
    | 592 => [(.read, reg s .x2 + 144, 8)]
    | 644 => [(.write, reg s .x2 + 136, 8)]
    | 646 => [(.read, reg s .x10, 1)]
    | 650 => [(.write, reg s .x2 + 112, 1)]
    | 656 => [(.write, reg s .x2 + 120, 8)]
    | 672 => [(.read, reg s .x2 + 136, 8)]
    | 676 => [(.read, reg s .x2 + 128, 8)]
    | 706 => [(.write, reg s .x2 + 136, 8)]
    | 708 => [(.read, reg s .x10, 1)]
    | 712 => [(.write, reg s .x2 + 112, 1)]
    | 716 => [(.read, reg s .x10 + 1, 1)]
    | 720 => [(.write, reg s .x2 + 113, 1)]
    | 724 => [(.write, reg s .x2 + 120, 8)]
    | 740 => [(.read, reg s .x2 + 136, 8)]
    | 744 => [(.read, reg s .x2 + 128, 8)]
    | 776 => [(.write, reg s .x2 + 136, 8)]
    | 778 => [(.read, reg s .x10, 1)]
    | 782 => [(.write, reg s .x2 + 112, 1)]
    | 786 => [(.read, reg s .x10 + 1, 1)]
    | 790 => [(.write, reg s .x2 + 113, 1)]
    | 794 => [(.write, reg s .x2 + 120, 8)]
    | 810 => [(.read, reg s .x2 + 136, 8)]
    | 814 => [(.read, reg s .x2 + 128, 8)]
    | 844 => [(.write, reg s .x2 + 136, 8)]
    | 846 => [(.read, reg s .x10, 1)]
    | 850 => [(.write, reg s .x2 + 112, 1)]
    | 854 => [(.read, reg s .x10 + 1, 1)]
    | 858 => [(.write, reg s .x2 + 113, 1)]
    | 862 => [(.write, reg s .x2 + 120, 8)]
    | 878 => [(.read, reg s .x2 + 136, 8)]
    | 882 => [(.read, reg s .x2 + 128, 8)]
    | 922 => [(.write, reg s .x2 + 136, 8)]
    | 924 => [(.read, reg s .x10, 1)]
    | 928 => [(.write, reg s .x2 + 112, 1)]
    | 932 => [(.read, reg s .x10 + 1, 1)]
    | 936 => [(.write, reg s .x2 + 113, 1)]
    | 940 => [(.write, reg s .x2 + 120, 8)]
    | 956 => [(.read, reg s .x2 + 136, 8)]
    | 960 => [(.read, reg s .x2 + 128, 8)]
    | 990 => [(.write, reg s .x2 + 136, 8)]
    | 992 => [(.read, reg s .x10, 1)]
    | 996 => [(.write, reg s .x2 + 112, 1)]
    | 1000 => [(.read, reg s .x10 + 1, 1)]
    | 1004 => [(.write, reg s .x2 + 113, 1)]
    | 1008 => [(.write, reg s .x2 + 120, 8)]
    | 1024 => [(.read, reg s .x2 + 136, 8)]
    | 1028 => [(.read, reg s .x2 + 128, 8)]
    | 1034 => [(.write, reg s .x2 + 144, 8)]
    | 1050 => [(.write, reg s .x2 + 136, 8)]
    | 1052 => [(.read, reg s .x10, 1)]
    | 1056 => [(.write, reg s .x2 + 112, 1)]
    | 1060 => [(.read, reg s .x10 + 1, 1)]
    | 1064 => [(.write, reg s .x2 + 113, 1)]
    | 1068 => [(.write, reg s .x2 + 120, 8)]
    | 1084 => [(.read, reg s .x2 + 136, 8)]
    | 1088 => [(.read, reg s .x2 + 128, 8)]
    | 1098 => [(.read, reg s .x2 + 144, 8)]
    | 1172 => [(.write, reg s .x2 + 112, 8)]
    | 1188 => [(.read, reg s .x10, 1)]
    | 1192 => [(.write, reg s .x7, 1)]
    | 1214 => [(.read, reg s .x2 + 120, 8)]
    | 1238 => [(.write, reg s .x2 + 112, 8)]
    | 1254 => [(.read, reg s .x10, 1)]
    | 1258 => [(.write, reg s .x7, 1)]
    | 1280 => [(.read, reg s .x2 + 120, 8)]
    | 1298 => [(.write, reg s .x2 + 152, 8)]
    | 1300 => [(.write, reg s .x2 + 160, 8)]
    | 1364 => [(.read, reg s .x18 + 16, 8)]
    | 1388 => [(.read, reg s .x2 + 152, 8)]
    | 1390 => [(.read, reg s .x2 + 160, 8)]
    | 1398 => [(.write, reg s .x18 + 8, 8)]
    | 1402 => [(.write, reg s .x18 + 632, 8)]
    | 1406 => [(.write, reg s .x18 + 640, 8)]
    | 1450 => [(.read, reg s .x2, 8)]
    | 1452 => [(.read, reg s .x2 + 8, 8)]
    | 1454 => [(.read, reg s .x2 + 16, 8)]
    | 1456 => [(.read, reg s .x2 + 24, 8)]
    | 1458 => [(.read, reg s .x2 + 32, 8)]
    | 1460 => [(.read, reg s .x2 + 40, 8)]
    | 1462 => [(.read, reg s .x2 + 48, 8)]
    | 1464 => [(.read, reg s .x2 + 56, 8)]
    | 1466 => [(.read, reg s .x2 + 64, 8)]
    | 1468 => [(.read, reg s .x2 + 72, 8)]
    | 1470 => [(.read, reg s .x2 + 80, 8)]
    | 1472 => [(.read, reg s .x2 + 88, 8)]
    | 1474 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.OnClientHello.RISCV64
