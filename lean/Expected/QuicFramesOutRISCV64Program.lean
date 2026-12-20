import Expected.QuicFramesOutLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.FramesOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered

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
    | 30 => [(.read, reg s .x11, 8)]
    | 34 => [(.read, reg s .x11 + 8, 8)]
    | 42 => [(.read, reg s .x12 + 32, 8)]
    | 46 => [(.read, reg s .x11 + 16, 8)]
    | 60 => [(.read, reg s .x9 + 8, 8)]
    | 70 => [(.read, reg s .x24 + 72, 8)]
    | 78 => [(.read, reg s .x24 + 40, 8)]
    | 82 => [(.read, reg s .x24, 8)]
    | 104 => [(.read, reg s .x24 + 48, 8)]
    | 108 => [(.read, reg s .x25 + 208, 8)]
    | 120 => [(.write, reg s .x2 + 112, 8)]
    | 122 => [(.write, reg s .x2 + 120, 8)]
    | 136 => [(.read, reg s .x2 + 128, 8)]
    | 150 => [(.read, reg s .x25 + 208, 8)]
    | 154 => [(.write, reg s .x2 + 112, 8)]
    | 156 => [(.write, reg s .x2 + 120, 8)]
    | 158 => [(.write, reg s .x2 + 128, 8)]
    | 170 => [(.read, reg s .x2 + 136, 8)]
    | 182 => [(.write, reg s .x24 + 40, 8)]
    | 188 => [(.write, reg s .x24 + 48, 8)]
    | 192 => [(.read, reg s .x24, 8)]
    | 200 => [(.write, reg s .x24, 8)]
    | 206 => [(.read, reg s .x9 + 72, 8)]
    | 228 => [(.read, reg s .x9 + 72, 8)]
    | 252 => [(.write, reg s .x19, 1)]
    | 258 => [(.write, reg s .x19 + 1, 1)]
    | 262 => [(.write, reg s .x19 + 2, 1)]
    | 266 => [(.write, reg s .x19 + 3, 1)]
    | 276 => [(.write, reg s .x19, 1)]
    | 284 => [(.read, reg s .x9 + 80, 8)]
    | 286 => [(.write, reg s .x2 + 144, 8)]
    | 290 => [(.write, reg s .x2 + 152, 8)]
    | 292 => [(.write, reg s .x2 + 176, 8)]
    | 308 => [(.read, reg s .x2 + 176, 8)]
    | 312 => [(.read, reg s .x2 + 160, 8)]
    | 328 => [(.read, reg s .x11, 8)]
    | 330 => [(.write, reg s .x10, 8)]
    | 342 => [(.read, reg s .x11, 1)]
    | 346 => [(.write, reg s .x10, 1)]
    | 358 => [(.write, reg s .x10, 1)]
    | 366 => [(.read, reg s .x9 + 72, 8)]
    | 378 => [(.write, reg s .x19, 1)]
    | 392 => [(.write, reg s .x2 + 208, 8)]
    | 402 => [(.read, reg s .x2 + 216, 8)]
    | 406 => [(.read, reg s .x10, 8)]
    | 426 => [(.write, reg s .x2 + 208, 8)]
    | 436 => [(.read, reg s .x2 + 216, 8)]
    | 440 => [(.read, reg s .x10, 8)]
    | 460 => [(.read, reg s .x9 + 72, 8)]
    | 468 => [(.write, reg s .x9 + 72, 8)]
    | 474 => [(.read, reg s .x24 + 384, 8)]
    | 478 => [(.read, reg s .x24 + 376, 8)]
    | 488 => [(.write, reg s .x2 + 192, 8)]
    | 506 => [(.read, reg s .x2 + 200, 8)]
    | 526 => [(.read, reg s .x24 + 384, 8)]
    | 530 => [(.read, reg s .x24 + 376, 8)]
    | 546 => [(.write, reg s .x19, 1)]
    | 552 => [(.write, reg s .x2 + 192, 8)]
    | 554 => [(.write, reg s .x2 + 200, 8)]
    | 560 => [(.write, reg s .x2 + 144, 8)]
    | 564 => [(.write, reg s .x2 + 152, 8)]
    | 566 => [(.write, reg s .x2 + 176, 8)]
    | 582 => [(.read, reg s .x2 + 176, 8)]
    | 586 => [(.read, reg s .x2 + 160, 8)]
    | 602 => [(.read, reg s .x11, 8)]
    | 604 => [(.write, reg s .x10, 8)]
    | 616 => [(.read, reg s .x11, 1)]
    | 620 => [(.write, reg s .x10, 1)]
    | 632 => [(.read, reg s .x2 + 200, 8)]
    | 634 => [(.write, reg s .x2 + 112, 8)]
    | 636 => [(.write, reg s .x2 + 128, 8)]
    | 646 => [(.read, reg s .x2 + 128, 8)]
    | 648 => [(.read, reg s .x2 + 120, 1)]
    | 652 => [(.write, reg s .x10, 1)]
    | 656 => [(.read, reg s .x2 + 121, 1)]
    | 660 => [(.write, reg s .x10 + 1, 1)]
    | 666 => [(.read, reg s .x24 + 368, 8)]
    | 672 => [(.read, reg s .x2 + 192, 8)]
    | 674 => [(.read, reg s .x2 + 200, 8)]
    | 680 => [(.write, reg s .x2 + 224, 8)]
    | 684 => [(.write, reg s .x2 + 232, 8)]
    | 700 => [(.read, reg s .x2 + 232, 8)]
    | 704 => [(.read, reg s .x2 + 224, 8)]
    | 720 => [(.read, reg s .x11, 8)]
    | 722 => [(.write, reg s .x10, 8)]
    | 734 => [(.read, reg s .x11, 1)]
    | 738 => [(.write, reg s .x10, 1)]
    | 752 => [(.read, reg s .x2 + 192, 8)]
    | 754 => [(.read, reg s .x2 + 200, 8)]
    | 760 => [(.write, reg s .x24 + 384, 8)]
    | 774 => [(.write, reg s .x2 + 192, 8)]
    | 776 => [(.write, reg s .x2 + 200, 8)]
    | 800 => [(.read, reg s .x9 + 8, 8)]
    | 814 => [(.write, reg s .x2 + 112, 8)]
    | 816 => [(.read, reg s .x24, 8)]
    | 820 => [(.write, reg s .x2 + 120, 8)]
    | 826 => [(.write, reg s .x2 + 128, 8)]
    | 832 => [(.write, reg s .x2 + 136, 8)]
    | 850 => [(.read, reg s .x2 + 144, 8)]
    | 854 => [(.read, reg s .x21 + 40, 8)]
    | 866 => [(.read, reg s .x24, 8)]
    | 884 => [(.read, reg s .x9 + 72, 8)]
    | 904 => [(.write, reg s .x2 + 192, 8)]
    | 922 => [(.read, reg s .x2 + 200, 8)]
    | 928 => [(.write, reg s .x19, 1)]
    | 942 => [(.read, reg s .x9 + 72, 8)]
    | 954 => [(.write, reg s .x9 + 72, 8)]
    | 958 => [(.read, reg s .x24, 8)]
    | 966 => [(.write, reg s .x24, 8)]
    | 974 => [(.write, reg s .x23, 8)]
    | 980 => [(.read, reg s .x2, 8)]
    | 982 => [(.read, reg s .x2 + 8, 8)]
    | 984 => [(.read, reg s .x2 + 16, 8)]
    | 986 => [(.read, reg s .x2 + 24, 8)]
    | 988 => [(.read, reg s .x2 + 32, 8)]
    | 990 => [(.read, reg s .x2 + 40, 8)]
    | 992 => [(.read, reg s .x2 + 48, 8)]
    | 994 => [(.read, reg s .x2 + 56, 8)]
    | 996 => [(.read, reg s .x2 + 64, 8)]
    | 998 => [(.read, reg s .x2 + 72, 8)]
    | 1000 => [(.read, reg s .x2 + 80, 8)]
    | 1002 => [(.read, reg s .x2 + 88, 8)]
    | 1004 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.FramesOut.RISCV64
