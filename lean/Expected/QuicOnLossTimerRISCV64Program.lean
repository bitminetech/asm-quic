import Expected.QuicOnLossTimerLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered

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
    | 24 => [(.read, reg s .x11, 8)]
    | 36 => [(.write, reg s .x2 + 128, 8)]
    | 46 => [(.read, reg s .x2 + 136, 8)]
    | 50 => [(.read, reg s .x10 + 56, 8)]
    | 80 => [(.write, reg s .x2 + 112, 8)]
    | 82 => [(.write, reg s .x2 + 120, 8)]
    | 96 => [(.read, reg s .x31 + 145, 8)]
    | 128 => [(.write, reg s .x2 + 128, 8)]
    | 138 => [(.read, reg s .x2 + 136, 8)]
    | 144 => [(.read, reg s .x21 + 488, 8)]
    | 158 => [(.read, reg s .x9 + 72, 8)]
    | 174 => [(.write, reg s .x2 + 112, 8)]
    | 186 => [(.read, reg s .x2 + 120, 8)]
    | 192 => [(.read, reg s .x21 + 64, 8)]
    | 236 => [(.write, reg s .x2 + 128, 8)]
    | 246 => [(.read, reg s .x2 + 136, 8)]
    | 250 => [(.read, reg s .x10, 8)]
    | 274 => [(.write, reg s .x2 + 128, 8)]
    | 284 => [(.read, reg s .x2 + 136, 8)]
    | 290 => [(.read, reg s .x21, 8)]
    | 298 => [(.write, reg s .x21, 8)]
    | 312 => [(.write, reg s .x2 + 112, 8)]
    | 314 => [(.write, reg s .x2 + 120, 8)]
    | 326 => [(.read, reg s .x2 + 128, 8)]
    | 328 => [(.write, reg s .x21 + 384, 8)]
    | 336 => [(.read, reg s .x31 + 249, 8)]
    | 350 => [(.write, reg s .x31 + 249, 8)]
    | 364 => [(.read, reg s .x2, 8)]
    | 366 => [(.read, reg s .x2 + 8, 8)]
    | 368 => [(.read, reg s .x2 + 16, 8)]
    | 370 => [(.read, reg s .x2 + 24, 8)]
    | 372 => [(.read, reg s .x2 + 32, 8)]
    | 374 => [(.read, reg s .x2 + 40, 8)]
    | 376 => [(.read, reg s .x2 + 48, 8)]
    | 378 => [(.read, reg s .x2 + 56, 8)]
    | 380 => [(.read, reg s .x2 + 64, 8)]
    | 382 => [(.read, reg s .x2 + 72, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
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

end Quic.OnLossTimer.RISCV64
