import Expected.QuicRefLostRISCV64Image

noncomputable section

namespace Quic.RefLost.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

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
    | 24 => [(.read, reg s .x11, 8)]
    | 28 => [(.read, reg s .x11 + 8, 8)]
    | 34 => [(.read, reg s .x8, 1)]
    | 62 => [(.read, reg s .x2 + 80, 8)]
    | 66 => [(.read, reg s .x10, 8)]
    | 78 => [(.read, reg s .x8 + 8, 8)]
    | 88 => [(.read, reg s .x10 + 384, 8)]
    | 96 => [(.write, reg s .x10 + 384, 8)]
    | 138 => [(.read, reg s .x8 + 4, 4)]
    | 142 => [(.write, reg s .x18 + 224, 8)]
    | 182 => [(.read, reg s .x2 + 80, 8)]
    | 192 => [(.read, reg s .x8 + 8, 8)]
    | 198 => [(.read, reg s .x8 + 14, 2)]
    | 204 => [(.read, reg s .x8 + 1, 1)]
    | 210 => [(.write, reg s .x2 + 80, 8)]
    | 212 => [(.write, reg s .x2 + 88, 8)]
    | 214 => [(.write, reg s .x2 + 96, 8)]
    | 224 => [(.read, reg s .x10 + 48, 8)]
    | 230 => [(.write, reg s .x10 + 48, 8)]
    | 234 => [(.read, reg s .x18 + 72, 8)]
    | 242 => [(.write, reg s .x18 + 72, 8)]
    | 248 => [(.read, reg s .x2, 8)]
    | 250 => [(.read, reg s .x2 + 8, 8)]
    | 252 => [(.read, reg s .x2 + 16, 8)]
    | 254 => [(.read, reg s .x2 + 24, 8)]
    | 256 => [(.read, reg s .x2 + 32, 8)]
    | 258 => [(.read, reg s .x2 + 40, 8)]
    | 260 => [(.read, reg s .x2 + 48, 8)]
    | 262 => [(.read, reg s .x2 + 56, 8)]
    | 264 => [(.read, reg s .x2 + 64, 8)]
    | 266 => [(.read, reg s .x2 + 72, 8)]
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

end Quic.RefLost.RISCV64
