import Models.QuicCopyRISCV64
import Expected.QuicRandomLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.Random.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Random.Registered

def copyOff : Nat := 2^64 - 608

def sites := rvSites ++ Quic.Copy.RISCV64.sites.map (copyOff + ·)

def validBytes (off n : Nat) := off+n ≤ 220 ∨ (copyOff ≤ off ∧ off+n ≤ copyOff+52)

def codeByte (i : Nat) : BitVec 8 :=
  if i < 220 then (fetchImage .linuxRV)[i]!.toBitVec
  else Quic.Copy.RISCV64.imageBytes[i-copyOff]!

def halfword (off : Nat) : BitVec 16 := codeByte (off+1) ++ codeByte off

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
    | 40 => [(.write, reg s .x2 + 112, 8)]
    | 44 => [(.write, reg s .x2 + 120, 8)]
    | 50 => [(.write, reg s .x2 + 128, 8)]
    | 52 => [(.read, reg s .x25 + 224, 8)]
    | 56 => [(.write, reg s .x2 + 136, 8)]
    | 58 => [(.read, reg s .x25 + 232, 8)]
    | 62 => [(.write, reg s .x2 + 144, 8)]
    | 64 => [(.read, reg s .x25 + 240, 8)]
    | 68 => [(.write, reg s .x2 + 152, 8)]
    | 70 => [(.read, reg s .x25 + 248, 8)]
    | 74 => [(.write, reg s .x2 + 160, 8)]
    | 76 => [(.read, reg s .x25 + 256, 8)]
    | 80 => [(.write, reg s .x2 + 168, 8)]
    | 84 => [(.write, reg s .x25 + 256, 8)]
    | 114 => [(.write, reg s .x2 + 208, 8)]
    | 118 => [(.write, reg s .x2 + 216, 8)]
    | 134 => [(.read, reg s .x2 + 216, 8)]
    | 138 => [(.read, reg s .x2 + 208, 8)]
    | 154 => [(.read, reg s .x11, 8)]
    | 156 => [(.write, reg s .x10, 8)]
    | 168 => [(.read, reg s .x11, 1)]
    | 172 => [(.write, reg s .x10, 1)]
    | 188 => [(.read, reg s .x2, 8)]
    | 190 => [(.read, reg s .x2 + 8, 8)]
    | 192 => [(.read, reg s .x2 + 16, 8)]
    | 194 => [(.read, reg s .x2 + 24, 8)]
    | 196 => [(.read, reg s .x2 + 32, 8)]
    | 198 => [(.read, reg s .x2 + 40, 8)]
    | 200 => [(.read, reg s .x2 + 48, 8)]
    | 202 => [(.read, reg s .x2 + 56, 8)]
    | 204 => [(.read, reg s .x2 + 64, 8)]
    | 206 => [(.read, reg s .x2 + 72, 8)]
    | 208 => [(.read, reg s .x2 + 80, 8)]
    | 210 => [(.read, reg s .x2 + 88, 8)]
    | 212 => [(.read, reg s .x2 + 96, 8)]
    | _ =>
      if off = copyOff then [(.read, reg s .x12, 8)]
      else if off = copyOff+16 then [(.read, reg s .x11, 8)]
      else if off = copyOff+18 then [(.write, reg s .x10, 8)]
      else if off = copyOff+30 then [(.read, reg s .x11, 1)]
      else if off = copyOff+34 then [(.write, reg s .x10, 1)]
      else []⟩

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

end Quic.Random.RISCV64
