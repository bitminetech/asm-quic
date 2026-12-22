import Expected.QuicMessageHashLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.MessageHash.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.MessageHash.Registered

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
    | 38 => [(.write, reg s .x18 + 728, 1)]
    | 42 => [(.write, reg s .x18 + 729, 1)]
    | 46 => [(.write, reg s .x18 + 730, 1)]
    | 54 => [(.write, reg s .x18 + 731, 1)]
    | 70 => [(.write, reg s .x2 + 112, 8)]
    | 74 => [(.write, reg s .x2 + 120, 8)]
    | 90 => [(.read, reg s .x2 + 120, 8)]
    | 94 => [(.read, reg s .x2 + 112, 8)]
    | 110 => [(.read, reg s .x11, 8)]
    | 112 => [(.write, reg s .x10, 8)]
    | 124 => [(.read, reg s .x11, 1)]
    | 128 => [(.write, reg s .x10, 1)]
    | 144 => [(.write, reg s .x18 + 720, 8)]
    | 148 => [(.read, reg s .x2, 8)]
    | 150 => [(.read, reg s .x2 + 8, 8)]
    | 152 => [(.read, reg s .x2 + 16, 8)]
    | 154 => [(.read, reg s .x2 + 24, 8)]
    | 156 => [(.read, reg s .x2 + 32, 8)]
    | 158 => [(.read, reg s .x2 + 40, 8)]
    | 160 => [(.read, reg s .x2 + 48, 8)]
    | 162 => [(.read, reg s .x2 + 56, 8)]
    | 164 => [(.read, reg s .x2 + 64, 8)]
    | 166 => [(.read, reg s .x2 + 72, 8)]
    | 168 => [(.read, reg s .x2 + 80, 8)]
    | 170 => [(.read, reg s .x2 + 88, 8)]
    | 172 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.MessageHash.RISCV64
