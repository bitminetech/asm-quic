import Models.QuicCopyRISCV64
import Expected.QuicSendVNLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.SendVN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.SendVN.Registered

def copyOff : Nat := 2^64 - 46176
def randomOff : Nat := 2^64 - 45568
def actionOff : Nat := 2^64 - 45200

def sites := rvSites ++ Quic.Copy.RISCV64.sites.map (copyOff + ·)

def validBytes (off n : Nat) := off+n ≤ 436 ∨ (copyOff ≤ off ∧ off+n ≤ copyOff+52)

def codeByte (i : Nat) : BitVec 8 :=
  if i < 436 then (fetchImage .linuxRV)[i]!.toBitVec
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
    | 30 => [(.read, reg s .x18 + 8, 8)]
    | 34 => [(.read, reg s .x18 + 24, 8)]
    | 52 => [(.write, reg s .x2 + 128, 8)]
    | 54 => [(.write, reg s .x2 + 136, 8)]
    | 56 => [(.read, reg s .x26 + 8, 8)]
    | 72 => [(.read, reg s .x2 + 144, 8)]
    | 74 => [(.read, reg s .x26 + 8, 8)]
    | 82 => [(.read, reg s .x21 + 16, 8)]
    | 86 => [(.write, reg s .x20 + 16, 8)]
    | 102 => [(.write, reg s .x2 + 112, 8)]
    | 106 => [(.write, reg s .x2 + 120, 8)]
    | 122 => [(.read, reg s .x2 + 120, 8)]
    | 126 => [(.read, reg s .x2 + 112, 8)]
    | 142 => [(.read, reg s .x11, 8)]
    | 144 => [(.write, reg s .x10, 8)]
    | 156 => [(.read, reg s .x11, 1)]
    | 160 => [(.write, reg s .x10, 1)]
    | 172 => [(.write, reg s .x20 + 56, 8)]
    | 188 => [(.read, reg s .x22, 1)]
    | 196 => [(.write, reg s .x22, 1)]
    | 200 => [(.write, reg s .x22 + 1, 1)]
    | 204 => [(.write, reg s .x22 + 2, 1)]
    | 208 => [(.write, reg s .x22 + 3, 1)]
    | 212 => [(.write, reg s .x22 + 4, 1)]
    | 216 => [(.read, reg s .x18 + 24, 8)]
    | 220 => [(.write, reg s .x22 + 5, 1)]
    | 228 => [(.read, reg s .x18 + 16, 8)]
    | 232 => [(.write, reg s .x2 + 112, 8)]
    | 236 => [(.write, reg s .x2 + 120, 8)]
    | 252 => [(.read, reg s .x2 + 120, 8)]
    | 256 => [(.read, reg s .x2 + 112, 8)]
    | 272 => [(.read, reg s .x11, 8)]
    | 274 => [(.write, reg s .x10, 8)]
    | 286 => [(.read, reg s .x11, 1)]
    | 290 => [(.write, reg s .x10, 1)]
    | 302 => [(.read, reg s .x18 + 8, 8)]
    | 306 => [(.write, reg s .x10, 1)]
    | 312 => [(.read, reg s .x18, 8)]
    | 316 => [(.write, reg s .x2 + 112, 8)]
    | 320 => [(.write, reg s .x2 + 120, 8)]
    | 336 => [(.read, reg s .x2 + 120, 8)]
    | 340 => [(.read, reg s .x2 + 112, 8)]
    | 356 => [(.read, reg s .x11, 8)]
    | 358 => [(.write, reg s .x10, 8)]
    | 370 => [(.read, reg s .x11, 1)]
    | 374 => [(.write, reg s .x10, 1)]
    | 386 => [(.write, reg s .x10, 1)]
    | 390 => [(.write, reg s .x10 + 1, 1)]
    | 394 => [(.write, reg s .x10 + 2, 1)]
    | 400 => [(.write, reg s .x10 + 3, 1)]
    | 404 => [(.read, reg s .x2, 8)]
    | 406 => [(.read, reg s .x2 + 8, 8)]
    | 408 => [(.read, reg s .x2 + 16, 8)]
    | 410 => [(.read, reg s .x2 + 24, 8)]
    | 412 => [(.read, reg s .x2 + 32, 8)]
    | 414 => [(.read, reg s .x2 + 40, 8)]
    | 416 => [(.read, reg s .x2 + 48, 8)]
    | 418 => [(.read, reg s .x2 + 56, 8)]
    | 420 => [(.read, reg s .x2 + 64, 8)]
    | 422 => [(.read, reg s .x2 + 72, 8)]
    | 424 => [(.read, reg s .x2 + 80, 8)]
    | 426 => [(.read, reg s .x2 + 88, 8)]
    | 428 => [(.read, reg s .x2 + 96, 8)]
    | _ =>
      if off = copyOff then [(.read, reg s .x12, 8)]
      else if off = copyOff+16 then [(.read, reg s .x11, 8)]
      else if off = copyOff+18 then [(.write, reg s .x10, 8)]
      else if off = copyOff+30 then [(.read, reg s .x11, 1)]
      else if off = copyOff+34 then [(.write, reg s .x10, 1)]
      else []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_OR (dst, src) => execute_C_OR dst src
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

end Quic.SendVN.RISCV64
