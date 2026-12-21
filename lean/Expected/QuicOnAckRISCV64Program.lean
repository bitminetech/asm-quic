import Expected.QuicOnAckLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.OnAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered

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
    | 40 => [(.read, reg s .x11 + 16, 8)]
    | 44 => [(.read, reg s .x11 + 24, 8)]
    | 54 => [(.read, reg s .x9 + 72, 8)]
    | 66 => [(.write, reg s .x2 + 144, 8)]
    | 70 => [(.write, reg s .x2 + 176, 8)]
    | 80 => [(.read, reg s .x2 + 184, 8)]
    | 86 => [(.read, reg s .x19 + 8, 8)]
    | 90 => [(.read, reg s .x24 + 16, 8)]
    | 106 => [(.read, reg s .x9 + 16, 8)]
    | 114 => [(.read, reg s .x9 + 72, 8)]
    | 136 => [(.write, reg s .x24 + 16, 8)]
    | 144 => [(.read, reg s .x31 + 145, 8)]
    | 156 => [(.read, reg s .x31 + 153, 8)]
    | 166 => [(.read, reg s .x5 + 16, 8)]
    | 170 => [(.read, reg s .x5, 8)]
    | 180 => [(.read, reg s .x5 + 16, 8)]
    | 192 => [(.read, reg s .x5, 8)]
    | 208 => [(.read, reg s .x30, 8)]
    | 218 => [(.read, reg s .x30 + 8, 8)]
    | 240 => [(.read, reg s .x19 + 8, 8)]
    | 252 => [(.read, reg s .x5 + 8, 8)]
    | 256 => [(.write, reg s .x2 + 112, 8)]
    | 262 => [(.write, reg s .x5 + 16, 8)]
    | 278 => [(.read, reg s .x31 + 169, 8)]
    | 288 => [(.write, reg s .x2 + 160, 8)]
    | 300 => [(.read, reg s .x2 + 168, 8)]
    | 306 => [(.read, reg s .x10 + 16, 8)]
    | 334 => [(.read, reg s .x10, 8)]
    | 350 => [(.read, reg s .x28, 8)]
    | 354 => [(.read, reg s .x28 + 8, 8)]
    | 388 => [(.read, reg s .x19 + 8, 8)]
    | 400 => [(.read, reg s .x10 + 8, 8)]
    | 404 => [(.write, reg s .x2 + 112, 8)]
    | 426 => [(.write, reg s .x10 + 16, 8)]
    | 438 => [(.write, reg s .x2 + 160, 8)]
    | 440 => [(.write, reg s .x2 + 168, 8)]
    | 444 => [(.write, reg s .x2 + 176, 8)]
    | 470 => [(.read, reg s .x25 + 208, 8)]
    | 480 => [(.read, reg s .x2 + 112, 8)]
    | 490 => [(.write, reg s .x2 + 128, 8)]
    | 502 => [(.write, reg s .x2 + 136, 8)]
    | 530 => [(.write, reg s .x2 + 120, 8)]
    | 532 => [(.write, reg s .x2 + 128, 8)]
    | 548 => [(.read, reg s .x31 + 169, 8)]
    | 558 => [(.write, reg s .x2 + 160, 8)]
    | 570 => [(.read, reg s .x2 + 168, 8)]
    | 576 => [(.read, reg s .x10 + 16, 8)]
    | 600 => [(.write, reg s .x10 + 16, 8)]
    | 604 => [(.read, reg s .x10 + 8, 8)]
    | 614 => [(.write, reg s .x2 + 120, 8)]
    | 616 => [(.write, reg s .x2 + 128, 8)]
    | 642 => [(.read, reg s .x31 + 145, 8)]
    | 656 => [(.read, reg s .x9 + 16, 8)]
    | 664 => [(.read, reg s .x9 + 72, 8)]
    | 678 => [(.write, reg s .x2 + 176, 8)]
    | 688 => [(.read, reg s .x2 + 184, 8)]
    | 692 => [(.read, reg s .x10 + 16, 8)]
    | 706 => [(.write, reg s .x31 + 249, 8)]
    | 722 => [(.read, reg s .x2, 8)]
    | 724 => [(.read, reg s .x2 + 8, 8)]
    | 726 => [(.read, reg s .x2 + 16, 8)]
    | 728 => [(.read, reg s .x2 + 24, 8)]
    | 730 => [(.read, reg s .x2 + 32, 8)]
    | 732 => [(.read, reg s .x2 + 40, 8)]
    | 734 => [(.read, reg s .x2 + 48, 8)]
    | 736 => [(.read, reg s .x2 + 56, 8)]
    | 738 => [(.read, reg s .x2 + 64, 8)]
    | 740 => [(.read, reg s .x2 + 72, 8)]
    | 742 => [(.read, reg s .x2 + 80, 8)]
    | 744 => [(.read, reg s .x2 + 88, 8)]
    | 746 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.OnAck.RISCV64
