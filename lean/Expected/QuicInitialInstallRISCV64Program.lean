import Expected.QuicInitialInstallLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.InitialInstall.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.InitialInstall.Registered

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
    | 40 => [(.read, reg s .x9 + 16, 8)]
    | 68 => [(.write, reg s .x2 + 208, 8)]
    | 72 => [(.write, reg s .x2 + 216, 8)]
    | 88 => [(.read, reg s .x2 + 216, 8)]
    | 92 => [(.read, reg s .x2 + 208, 8)]
    | 108 => [(.read, reg s .x11, 8)]
    | 110 => [(.write, reg s .x10, 8)]
    | 122 => [(.read, reg s .x11, 1)]
    | 126 => [(.write, reg s .x10, 1)]
    | 138 => [(.read, reg s .x9 + 16, 8)]
    | 158 => [(.write, reg s .x2 + 208, 8)]
    | 162 => [(.write, reg s .x2 + 216, 8)]
    | 178 => [(.read, reg s .x2 + 216, 8)]
    | 182 => [(.read, reg s .x2 + 208, 8)]
    | 198 => [(.read, reg s .x11, 8)]
    | 200 => [(.write, reg s .x10, 8)]
    | 212 => [(.read, reg s .x11, 1)]
    | 216 => [(.write, reg s .x10, 1)]
    | 228 => [(.read, reg s .x18, 8)]
    | 236 => [(.write, reg s .x18, 8)]
    | 240 => [(.read, reg s .x2, 8)]
    | 242 => [(.read, reg s .x2 + 8, 8)]
    | 244 => [(.read, reg s .x2 + 16, 8)]
    | 246 => [(.read, reg s .x2 + 24, 8)]
    | 248 => [(.read, reg s .x2 + 32, 8)]
    | 250 => [(.read, reg s .x2 + 40, 8)]
    | 252 => [(.read, reg s .x2 + 48, 8)]
    | 254 => [(.read, reg s .x2 + 56, 8)]
    | 256 => [(.read, reg s .x2 + 64, 8)]
    | 258 => [(.read, reg s .x2 + 72, 8)]
    | 260 => [(.read, reg s .x2 + 80, 8)]
    | 262 => [(.read, reg s .x2 + 88, 8)]
    | 264 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.InitialInstall.RISCV64
