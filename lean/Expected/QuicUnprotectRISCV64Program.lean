import Expected.QuicUnprotectLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.Unprotect.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Unprotect.Registered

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
    | 72 => [(.write, reg s .x2 + 112, 8)]
    | 76 => [(.write, reg s .x2 + 120, 8)]
    | 92 => [(.read, reg s .x2 + 120, 8)]
    | 96 => [(.read, reg s .x2 + 112, 8)]
    | 112 => [(.read, reg s .x11, 8)]
    | 114 => [(.write, reg s .x10, 8)]
    | 126 => [(.read, reg s .x11, 1)]
    | 130 => [(.write, reg s .x10, 1)]
    | 172 => [(.read, reg s .x18, 1)]
    | 184 => [(.read, reg s .x6, 1)]
    | 224 => [(.write, reg s .x11, 8)]
    | 228 => [(.read, reg s .x18, 1)]
    | 232 => [(.write, reg s .x10, 8)]
    | 240 => [(.read, reg s .x6, 1)]
    | 244 => [(.write, reg s .x10 + 1, 1)]
    | 248 => [(.read, reg s .x6 + 1, 1)]
    | 252 => [(.write, reg s .x10 + 2, 1)]
    | 256 => [(.read, reg s .x6 + 2, 1)]
    | 260 => [(.write, reg s .x10 + 3, 1)]
    | 264 => [(.read, reg s .x6 + 3, 1)]
    | 268 => [(.write, reg s .x10 + 4, 1)]
    | 288 => [(.read, reg s .x5 + 1, 1)]
    | 292 => [(.write, reg s .x6, 1)]
    | 296 => [(.read, reg s .x5 + 2, 1)]
    | 300 => [(.write, reg s .x6 + 1, 1)]
    | 304 => [(.read, reg s .x5 + 3, 1)]
    | 308 => [(.write, reg s .x6 + 2, 1)]
    | 312 => [(.read, reg s .x5 + 4, 1)]
    | 316 => [(.write, reg s .x6 + 3, 1)]
    | 320 => [(.read, reg s .x5, 1)]
    | 324 => [(.write, reg s .x18, 1)]
    | 330 => [(.read, reg s .x2, 8)]
    | 332 => [(.read, reg s .x2 + 8, 8)]
    | 334 => [(.read, reg s .x2 + 16, 8)]
    | 336 => [(.read, reg s .x2 + 24, 8)]
    | 338 => [(.read, reg s .x2 + 32, 8)]
    | 340 => [(.read, reg s .x2 + 40, 8)]
    | 342 => [(.read, reg s .x2 + 48, 8)]
    | 344 => [(.read, reg s .x2 + 56, 8)]
    | 346 => [(.read, reg s .x2 + 64, 8)]
    | 348 => [(.read, reg s .x2 + 72, 8)]
    | 350 => [(.read, reg s .x2 + 80, 8)]
    | 352 => [(.read, reg s .x2 + 88, 8)]
    | 354 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.Unprotect.RISCV64
