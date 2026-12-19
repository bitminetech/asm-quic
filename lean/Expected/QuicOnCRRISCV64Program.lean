import Expected.QuicOnCRLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.OnCR.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered

def halfword (off : Nat) : BitVec 16 :=
  let text := fetchImage .linuxRV
  text[off + 1]!.toBitVec ++ text[off]!.toBitVec

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (halfword off) then 4 else 2

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, fetchWidth pc off, match off with
    | 0 => [(.read, reg s .x11 + 8, 8)]
    | 2 => [(.read, reg s .x11, 8)]
    | 12 => [(.read, reg s .x28, 1)]
    | 44 => [(.read, reg s .x28, 1)]
    | 50 => [(.read, reg s .x28 + 1, 1)]
    | 88 => [(.read, reg s .x28, 1)]
    | 94 => [(.read, reg s .x28 + 1, 1)]
    | 104 => [(.read, reg s .x28 + 2, 1)]
    | 110 => [(.read, reg s .x28 + 3, 1)]
    | 140 => [(.read, reg s .x28, 1)]
    | 146 => [(.read, reg s .x28 + 1, 1)]
    | 160 => [(.read, reg s .x28 + 2, 1)]
    | 166 => [(.read, reg s .x28 + 3, 1)]
    | 244 => [(.read, reg s .x28 + 4, 1)]
    | 250 => [(.read, reg s .x28 + 5, 1)]
    | 282 => [(.read, reg s .x28, 1)]
    | 288 => [(.read, reg s .x28 + 1, 1)]
    | 332 => [(.write, reg s .x12, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_AND (dst, src) => execute_C_AND dst src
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

end Quic.OnCR.RISCV64
