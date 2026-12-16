import Expected.QuicDiscardSpaceRISCV64Image

noncomputable section

namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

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
    | 46 => [(.read, reg s .x2 + 112, 8)]
    | 50 => [(.read, reg s .x19, 8)]
    | 64 => [(.write, reg s .x19, 8)]
    | 76 => [(.read, reg s .x19 + 368, 8)]
    | 80 => [(.write, reg s .x2 + 112, 8)]
    | 90 => [(.read, reg s .x19 + 392, 8)]
    | 94 => [(.write, reg s .x2 + 112, 8)]
    | 104 => [(.write, reg s .x19 + 368, 8)]
    | 108 => [(.write, reg s .x19 + 392, 8)]
    | 112 => [(.write, reg s .x19 + 376, 8)]
    | 116 => [(.write, reg s .x19 + 384, 8)]
    | 120 => [(.write, reg s .x19 + 40, 8)]
    | 126 => [(.write, reg s .x19 + 48, 8)]
    | 130 => [(.write, reg s .x19 + 56, 8)]
    | 134 => [(.write, reg s .x19 + 64, 8)]
    | 142 => [(.write, reg s .x31 + 249, 8)]
    | 156 => [(.read, reg s .x2, 8)]
    | 158 => [(.read, reg s .x2 + 8, 8)]
    | 160 => [(.read, reg s .x2 + 16, 8)]
    | 162 => [(.read, reg s .x2 + 24, 8)]
    | 164 => [(.read, reg s .x2 + 32, 8)]
    | 166 => [(.read, reg s .x2 + 40, 8)]
    | 168 => [(.read, reg s .x2 + 48, 8)]
    | 170 => [(.read, reg s .x2 + 56, 8)]
    | 172 => [(.read, reg s .x2 + 64, 8)]
    | 174 => [(.read, reg s .x2 + 72, 8)]
    | 176 => [(.read, reg s .x2 + 80, 8)]
    | 178 => [(.read, reg s .x2 + 88, 8)]
    | 180 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.DiscardSpace.Machine.RISCV64
