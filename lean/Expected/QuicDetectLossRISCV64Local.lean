import Expected.QuicDetectLossRISCV64Image

noncomputable section

namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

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
    | 34 => [(.read, reg s .x11 + 8, 8)]
    | 46 => [(.write, reg s .x2 + 128, 8)]
    | 56 => [(.read, reg s .x2 + 136, 8)]
    | 64 => [(.write, reg s .x19 + 56, 8)]
    | 68 => [(.read, reg s .x19 + 16, 8)]
    | 82 => [(.read, reg s .x31 + 209, 8)]
    | 90 => [(.read, reg s .x31 + 225, 8)]
    | 124 => [(.read, reg s .x25 + 208, 8)]
    | 142 => [(.write, reg s .x2 + 160, 8)]
    | 144 => [(.write, reg s .x2 + 168, 8)]
    | 146 => [(.write, reg s .x2 + 176, 8)]
    | 152 => [(.read, reg s .x31 + 169, 8)]
    | 164 => [(.read, reg s .x31 + 153, 8)]
    | 172 => [(.read, reg s .x31 + 145, 8)]
    | 182 => [(.read, reg s .x5 + 16, 8)]
    | 186 => [(.read, reg s .x5, 8)]
    | 192 => [(.write, reg s .x2 + 144, 8)]
    | 194 => [(.write, reg s .x2 + 152, 8)]
    | 200 => [(.read, reg s .x31 + 169, 8)]
    | 210 => [(.write, reg s .x2 + 112, 8)]
    | 222 => [(.read, reg s .x2 + 120, 8)]
    | 228 => [(.read, reg s .x10 + 16, 8)]
    | 256 => [(.read, reg s .x10, 8)]
    | 264 => [(.read, reg s .x10 + 8, 8)]
    | 296 => [(.read, reg s .x19 + 56, 8)]
    | 304 => [(.write, reg s .x19 + 56, 8)]
    | 340 => [(.read, reg s .x31 + 241, 8)]
    | 348 => [(.read, reg s .x2 + 144, 8)]
    | 350 => [(.read, reg s .x2 + 152, 8)]
    | 358 => [(.read, reg s .x5 + 8, 8)]
    | 366 => [(.read, reg s .x5 + 16, 8)]
    | 386 => [(.write, reg s .x2 + 144, 8)]
    | 388 => [(.write, reg s .x2 + 152, 8)]
    | 390 => [(.read, reg s .x2 + 160, 8)]
    | 400 => [(.read, reg s .x2 + 168, 8)]
    | 408 => [(.write, reg s .x2 + 160, 8)]
    | 410 => [(.write, reg s .x2 + 168, 8)]
    | 416 => [(.read, reg s .x2 + 176, 8)]
    | 422 => [(.write, reg s .x2 + 176, 8)]
    | 432 => [(.write, reg s .x2 + 112, 8)]
    | 434 => [(.write, reg s .x2 + 120, 8)]
    | 436 => [(.write, reg s .x2 + 128, 8)]
    | 452 => [(.write, reg s .x2 + 112, 8)]
    | 466 => [(.read, reg s .x2 + 176, 8)]
    | 486 => [(.read, reg s .x2, 8)]
    | 488 => [(.read, reg s .x2 + 8, 8)]
    | 490 => [(.read, reg s .x2 + 16, 8)]
    | 492 => [(.read, reg s .x2 + 24, 8)]
    | 494 => [(.read, reg s .x2 + 32, 8)]
    | 496 => [(.read, reg s .x2 + 40, 8)]
    | 498 => [(.read, reg s .x2 + 48, 8)]
    | 500 => [(.read, reg s .x2 + 56, 8)]
    | 502 => [(.read, reg s .x2 + 64, 8)]
    | 504 => [(.read, reg s .x2 + 72, 8)]
    | 506 => [(.read, reg s .x2 + 80, 8)]
    | 508 => [(.read, reg s .x2 + 88, 8)]
    | 510 => [(.read, reg s .x2 + 96, 8)]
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

end Quic.DetectLoss.Machine.RISCV64
