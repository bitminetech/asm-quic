import Expected.QuicRecordGoneRISCV64Image

noncomputable section

namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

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
    | 32 => [(.read, reg s .x11 + 8, 8)]
    | 36 => [(.read, reg s .x11 + 16, 8)]
    | 44 => [(.read, reg s .x18 + 16, 8)]
    | 58 => [(.write, reg s .x18 + 16, 8)]
    | 84 => [(.read, reg s .x31 + 177, 8)]
    | 102 => [(.write, reg s .x31 + 177, 8)]
    | 120 => [(.write, reg s .x2 + 112, 8)]
    | 130 => [(.read, reg s .x2 + 120, 8)]
    | 134 => [(.read, reg s .x10 + 488, 8)]
    | 148 => [(.write, reg s .x10 + 488, 8)]
    | 152 => [(.read, reg s .x18 + 20, 1)]
    | 168 => [(.write, reg s .x2 + 112, 8)]
    | 188 => [(.write, reg s .x11 + 8, 8)]
    | 190 => [(.read, reg s .x18 + 18, 1)]
    | 194 => [(.write, reg s .x11 + 16, 8)]
    | 208 => [(.read, reg s .x2, 8)]
    | 210 => [(.read, reg s .x2 + 8, 8)]
    | 212 => [(.read, reg s .x2 + 16, 8)]
    | 214 => [(.read, reg s .x2 + 24, 8)]
    | 216 => [(.read, reg s .x2 + 32, 8)]
    | 218 => [(.read, reg s .x2 + 40, 8)]
    | 220 => [(.read, reg s .x2 + 48, 8)]
    | 222 => [(.read, reg s .x2 + 56, 8)]
    | 224 => [(.read, reg s .x2 + 64, 8)]
    | 226 => [(.read, reg s .x2 + 72, 8)]
    | 228 => [(.read, reg s .x2 + 80, 8)]
    | 230 => [(.read, reg s .x2 + 88, 8)]
    | 232 => [(.read, reg s .x2 + 96, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_ADDI16SP imm => execute_C_ADDI16SP imm
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs instruction => instruction
  | _ => Quic.HeapFree.RISCV64.expand inst

def execute (inst : instruction) : SailM ExecutionResult :=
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

def retire : SailM Bool := retireFetched execute

inductive Steps (wrapper : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Steps wrapper [] s s
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : Steps wrapper events u t) :
      Steps wrapper (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t

end Quic.RecordGone.RISCV64
