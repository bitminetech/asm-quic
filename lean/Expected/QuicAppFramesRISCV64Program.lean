import Expected.QuicAppFramesLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.AppFrames.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered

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
    | 46 => [(.read, reg s .x11 + 24, 8)]
    | 54 => [(.read, reg s .x11 + 16, 8)]
    | 66 => [(.write, reg s .x2 + 120, 8)]
    | 68 => [(.read, reg s .x9 + 72, 8)]
    | 86 => [(.write, reg s .x2 + 160, 8)]
    | 104 => [(.read, reg s .x2 + 168, 8)]
    | 110 => [(.write, reg s .x19, 1)]
    | 116 => [(.read, reg s .x9 + 72, 8)]
    | 124 => [(.write, reg s .x9 + 72, 8)]
    | 130 => [(.write, reg s .x2 + 144, 8)]
    | 132 => [(.write, reg s .x2 + 152, 8)]
    | 150 => [(.read, reg s .x9 + 72, 8)]
    | 176 => [(.write, reg s .x2 + 160, 8)]
    | 194 => [(.read, reg s .x2 + 168, 8)]
    | 200 => [(.write, reg s .x19, 1)]
    | 218 => [(.read, reg s .x11, 1)]
    | 222 => [(.write, reg s .x10, 1)]
    | 236 => [(.read, reg s .x9 + 72, 8)]
    | 248 => [(.write, reg s .x9 + 72, 8)]
    | 260 => [(.read, reg s .x9 + 224, 8)]
    | 282 => [(.write, reg s .x2 + 160, 8)]
    | 300 => [(.read, reg s .x2 + 168, 8)]
    | 306 => [(.write, reg s .x19, 1)]
    | 312 => [(.read, reg s .x9 + 224, 8)]
    | 316 => [(.write, reg s .x2 + 112, 8)]
    | 328 => [(.read, reg s .x2 + 128, 8)]
    | 332 => [(.read, reg s .x12, 1)]
    | 336 => [(.write, reg s .x19, 1)]
    | 350 => [(.write, reg s .x9 + 224, 8)]
    | 356 => [(.write, reg s .x2 + 144, 8)]
    | 358 => [(.write, reg s .x2 + 152, 8)]
    | 376 => [(.read, reg s .x9 + 72, 8)]
    | 400 => [(.write, reg s .x2 + 160, 8)]
    | 418 => [(.read, reg s .x2 + 168, 8)]
    | 424 => [(.write, reg s .x19, 1)]
    | 434 => [(.read, reg s .x31 + 81, 8)]
    | 438 => [(.write, reg s .x2 + 112, 8)]
    | 450 => [(.read, reg s .x2 + 128, 8)]
    | 454 => [(.read, reg s .x12, 1)]
    | 458 => [(.write, reg s .x19, 1)]
    | 470 => [(.read, reg s .x9 + 72, 8)]
    | 478 => [(.write, reg s .x9 + 72, 8)]
    | 484 => [(.write, reg s .x2 + 144, 8)]
    | 486 => [(.write, reg s .x2 + 152, 8)]
    | 504 => [(.read, reg s .x9 + 72, 8)]
    | 528 => [(.write, reg s .x2 + 160, 8)]
    | 546 => [(.read, reg s .x2 + 168, 8)]
    | 552 => [(.write, reg s .x19, 1)]
    | 562 => [(.read, reg s .x31 + 121, 8)]
    | 566 => [(.write, reg s .x2 + 112, 8)]
    | 578 => [(.read, reg s .x2 + 128, 8)]
    | 582 => [(.read, reg s .x12, 1)]
    | 586 => [(.write, reg s .x19, 1)]
    | 598 => [(.read, reg s .x9 + 72, 8)]
    | 606 => [(.write, reg s .x9 + 72, 8)]
    | 612 => [(.write, reg s .x2 + 144, 8)]
    | 614 => [(.write, reg s .x2 + 152, 8)]
    | 636 => [(.read, reg s .x31 + 137, 8)]
    | 648 => [(.write, reg s .x2 + 176, 8)]
    | 662 => [(.read, reg s .x2 + 184, 8)]
    | 666 => [(.read, reg s .x10 + 24, 8)]
    | 670 => [(.read, reg s .x10 + 32, 8)]
    | 684 => [(.write, reg s .x2 + 112, 8)]
    | 690 => [(.write, reg s .x2 + 120, 8)]
    | 692 => [(.read, reg s .x24, 8)]
    | 696 => [(.write, reg s .x2 + 128, 8)]
    | 702 => [(.write, reg s .x2 + 136, 8)]
    | 708 => [(.write, reg s .x2 + 144, 8)]
    | 726 => [(.read, reg s .x2 + 152, 8)]
    | 736 => [(.write, reg s .x26, 8)]
    | 742 => [(.read, reg s .x2, 8)]
    | 744 => [(.read, reg s .x2 + 8, 8)]
    | 746 => [(.read, reg s .x2 + 16, 8)]
    | 748 => [(.read, reg s .x2 + 24, 8)]
    | 750 => [(.read, reg s .x2 + 32, 8)]
    | 752 => [(.read, reg s .x2 + 40, 8)]
    | 754 => [(.read, reg s .x2 + 48, 8)]
    | 756 => [(.read, reg s .x2 + 56, 8)]
    | 758 => [(.read, reg s .x2 + 64, 8)]
    | 760 => [(.read, reg s .x2 + 72, 8)]
    | 762 => [(.read, reg s .x2 + 80, 8)]
    | 764 => [(.read, reg s .x2 + 88, 8)]
    | 766 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.AppFrames.RISCV64
