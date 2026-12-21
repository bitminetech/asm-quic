import Expected.QuicPacketBuildLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.PacketBuild.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered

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
    | 38 => [(.read, reg s .x11 + 16, 8)]
    | 46 => [(.write, reg s .x2 + 160, 8)]
    | 56 => [(.read, reg s .x2 + 168, 8)]
    | 68 => [(.write, reg s .x2 + 176, 8)]
    | 76 => [(.write, reg s .x21, 8)]
    | 82 => [(.write, reg s .x21 + 32, 8)]
    | 86 => [(.read, reg s .x24 + 8, 8)]
    | 90 => [(.write, reg s .x21 + 24, 8)]
    | 108 => [(.write, reg s .x19, 1)]
    | 112 => [(.write, reg s .x19 + 1, 1)]
    | 116 => [(.write, reg s .x19 + 2, 1)]
    | 120 => [(.write, reg s .x19 + 3, 1)]
    | 126 => [(.write, reg s .x19 + 4, 1)]
    | 130 => [(.read, reg s .x9 + 104, 8)]
    | 132 => [(.write, reg s .x19 + 5, 1)]
    | 146 => [(.read, reg s .x11, 1)]
    | 150 => [(.write, reg s .x10, 1)]
    | 164 => [(.write, reg s .x10, 1)]
    | 178 => [(.read, reg s .x11, 1)]
    | 182 => [(.write, reg s .x10, 1)]
    | 200 => [(.read, reg s .x9 + 16, 8)]
    | 204 => [(.read, reg s .x9 + 336, 8)]
    | 230 => [(.write, reg s .x2 + 112, 8)]
    | 234 => [(.write, reg s .x2 + 120, 8)]
    | 236 => [(.write, reg s .x2 + 144, 8)]
    | 252 => [(.read, reg s .x2 + 144, 8)]
    | 256 => [(.read, reg s .x2 + 128, 8)]
    | 272 => [(.read, reg s .x11, 8)]
    | 274 => [(.write, reg s .x10, 8)]
    | 286 => [(.read, reg s .x11, 1)]
    | 290 => [(.write, reg s .x10, 1)]
    | 308 => [(.read, reg s .x9 + 328, 8)]
    | 318 => [(.read, reg s .x11, 1)]
    | 322 => [(.write, reg s .x10, 1)]
    | 340 => [(.write, reg s .x21 + 56, 8)]
    | 348 => [(.read, reg s .x9 + 1992, 8)]
    | 358 => [(.write, reg s .x19, 1)]
    | 362 => [(.read, reg s .x9 + 104, 8)]
    | 374 => [(.read, reg s .x11, 1)]
    | 378 => [(.write, reg s .x10, 1)]
    | 392 => [(.read, reg s .x21 + 24, 8)]
    | 400 => [(.write, reg s .x22, 1)]
    | 408 => [(.write, reg s .x22 + 1, 1)]
    | 416 => [(.write, reg s .x22 + 2, 1)]
    | 420 => [(.write, reg s .x22 + 3, 1)]
    | 430 => [(.write, reg s .x21 + 8, 8)]
    | 440 => [(.write, reg s .x2 + 112, 8)]
    | 446 => [(.write, reg s .x2 + 120, 8)]
    | 452 => [(.write, reg s .x2 + 128, 8)]
    | 466 => [(.read, reg s .x2 + 136, 8)]
    | 472 => [(.write, reg s .x21 + 16, 8)]
    | 476 => [(.read, reg s .x24 + 8, 8)]
    | 482 => [(.write, reg s .x24 + 8, 8)]
    | 488 => [(.read, reg s .x2, 8)]
    | 490 => [(.read, reg s .x2 + 8, 8)]
    | 492 => [(.read, reg s .x2 + 16, 8)]
    | 494 => [(.read, reg s .x2 + 24, 8)]
    | 496 => [(.read, reg s .x2 + 32, 8)]
    | 498 => [(.read, reg s .x2 + 40, 8)]
    | 500 => [(.read, reg s .x2 + 48, 8)]
    | 502 => [(.read, reg s .x2 + 56, 8)]
    | 504 => [(.read, reg s .x2 + 64, 8)]
    | 506 => [(.read, reg s .x2 + 72, 8)]
    | 508 => [(.read, reg s .x2 + 80, 8)]
    | 510 => [(.read, reg s .x2 + 88, 8)]
    | 512 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.PacketBuild.RISCV64
