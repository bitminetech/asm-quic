import Expected.QuicStreamFrameLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.StreamFrame.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered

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
    | 40 => [(.read, reg s .x20 + 32, 8)]
    | 52 => [(.write, reg s .x2 + 224, 8)]
    | 70 => [(.read, reg s .x2 + 232, 8)]
    | 76 => [(.read, reg s .x20, 8)]
    | 88 => [(.read, reg s .x20 + 8, 8)]
    | 92 => [(.read, reg s .x20 + 16, 8)]
    | 106 => [(.write, reg s .x2 + 112, 8)]
    | 138 => [(.read, reg s .x2 + 120, 8)]
    | 140 => [(.read, reg s .x2 + 136, 8)]
    | 146 => [(.read, reg s .x20 + 48, 8)]
    | 150 => [(.read, reg s .x20 + 56, 8)]
    | 162 => [(.read, reg s .x20 + 8, 8)]
    | 166 => [(.read, reg s .x20 + 16, 8)]
    | 182 => [(.write, reg s .x2 + 168, 8)]
    | 184 => [(.write, reg s .x2 + 152, 8)]
    | 194 => [(.write, reg s .x2 + 216, 8)]
    | 196 => [(.write, reg s .x2 + 224, 8)]
    | 206 => [(.read, reg s .x20, 8)]
    | 210 => [(.write, reg s .x2 + 192, 8)]
    | 212 => [(.write, reg s .x2 + 200, 8)]
    | 214 => [(.read, reg s .x25, 8)]
    | 218 => [(.write, reg s .x2 + 208, 8)]
    | 236 => [(.read, reg s .x20 + 56, 8)]
    | 242 => [(.read, reg s .x2 + 168, 8)]
    | 248 => [(.write, reg s .x19, 1)]
    | 256 => [(.read, reg s .x2 + 120, 8)]
    | 258 => [(.read, reg s .x11, 1)]
    | 262 => [(.write, reg s .x19, 1)]
    | 276 => [(.read, reg s .x2 + 136, 8)]
    | 278 => [(.read, reg s .x11, 1)]
    | 282 => [(.write, reg s .x19, 1)]
    | 294 => [(.read, reg s .x2 + 160, 1)]
    | 298 => [(.write, reg s .x19, 1)]
    | 302 => [(.read, reg s .x2 + 161, 1)]
    | 306 => [(.write, reg s .x19 + 1, 1)]
    | 312 => [(.write, reg s .x2 + 176, 1)]
    | 316 => [(.write, reg s .x2 + 177, 1)]
    | 320 => [(.read, reg s .x18, 4)]
    | 324 => [(.write, reg s .x2 + 178, 2)]
    | 328 => [(.read, reg s .x20 + 24, 4)]
    | 332 => [(.write, reg s .x2 + 180, 4)]
    | 334 => [(.read, reg s .x20, 8)]
    | 346 => [(.write, reg s .x2 + 184, 8)]
    | 364 => [(.write, reg s .x23, 8)]
    | 368 => [(.write, reg s .x23 + 8, 8)]
    | 374 => [(.write, reg s .x23, 8)]
    | 378 => [(.write, reg s .x23 + 8, 8)]
    | 392 => [(.read, reg s .x2, 8)]
    | 394 => [(.read, reg s .x2 + 8, 8)]
    | 396 => [(.read, reg s .x2 + 16, 8)]
    | 398 => [(.read, reg s .x2 + 24, 8)]
    | 400 => [(.read, reg s .x2 + 32, 8)]
    | 402 => [(.read, reg s .x2 + 40, 8)]
    | 404 => [(.read, reg s .x2 + 48, 8)]
    | 406 => [(.read, reg s .x2 + 56, 8)]
    | 408 => [(.read, reg s .x2 + 64, 8)]
    | 410 => [(.read, reg s .x2 + 72, 8)]
    | 412 => [(.read, reg s .x2 + 80, 8)]
    | 414 => [(.read, reg s .x2 + 88, 8)]
    | 416 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.StreamFrame.RISCV64
