import Expected.QuicOnStreamWriteLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.OnStreamWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered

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
    | 38 => [(.read, reg s .x2 + 80, 8)]
    | 46 => [(.read, reg s .x18 + 48, 8)]
    | 64 => [(.read, reg s .x21 + 24, 8)]
    | 72 => [(.read, reg s .x18 + 96, 8)]
    | 90 => [(.read, reg s .x18 + 88, 8)]
    | 100 => [(.read, reg s .x9 + 144, 8)]
    | 112 => [(.write, reg s .x2 + 96, 8)]
    | 124 => [(.read, reg s .x2 + 104, 8)]
    | 134 => [(.write, reg s .x20, 8)]
    | 138 => [(.write, reg s .x20 + 8, 8)]
    | 150 => [(.write, reg s .x2 + 96, 8)]
    | 158 => [(.read, reg s .x18 + 80, 8)]
    | 168 => [(.write, reg s .x5, 8)]
    | 174 => [(.write, reg s .x18 + 72, 8)]
    | 178 => [(.read, reg s .x18 + 96, 8)]
    | 182 => [(.write, reg s .x18 + 88, 8)]
    | 186 => [(.write, reg s .x18 + 80, 8)]
    | 190 => [(.read, reg s .x18 + 96, 8)]
    | 196 => [(.write, reg s .x18 + 96, 8)]
    | 208 => [(.write, reg s .x12, 8)]
    | 218 => [(.read, reg s .x2, 8)]
    | 220 => [(.read, reg s .x2 + 8, 8)]
    | 222 => [(.read, reg s .x2 + 16, 8)]
    | 224 => [(.read, reg s .x2 + 24, 8)]
    | 226 => [(.read, reg s .x2 + 32, 8)]
    | 228 => [(.read, reg s .x2 + 40, 8)]
    | 230 => [(.read, reg s .x2 + 48, 8)]
    | 232 => [(.read, reg s .x2 + 56, 8)]
    | 234 => [(.read, reg s .x2 + 64, 8)]
    | 236 => [(.read, reg s .x2 + 72, 8)]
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

end Quic.OnStreamWrite.RISCV64
