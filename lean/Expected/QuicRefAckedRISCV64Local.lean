import Expected.QuicRefAckedRISCV64Image

noncomputable section

namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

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
    | 28 => [(.read, reg s .x8, 1)]
    | 50 => [(.read, reg s .x2 + 80, 8)]
    | 54 => [(.read, reg s .x8, 1)]
    | 64 => [(.read, reg s .x8 + 8, 8)]
    | 70 => [(.read, reg s .x8 + 14, 2)]
    | 74 => [(.read, reg s .x8 + 1, 1)]
    | 80 => [(.write, reg s .x2 + 88, 8)]
    | 82 => [(.write, reg s .x2 + 96, 8)]
    | 84 => [(.write, reg s .x2 + 104, 8)]
    | 108 => [(.read, reg s .x2, 8)]
    | 110 => [(.read, reg s .x2 + 8, 8)]
    | 112 => [(.read, reg s .x2 + 16, 8)]
    | 114 => [(.read, reg s .x2 + 24, 8)]
    | 116 => [(.read, reg s .x2 + 32, 8)]
    | 118 => [(.read, reg s .x2 + 40, 8)]
    | 120 => [(.read, reg s .x2 + 48, 8)]
    | 122 => [(.read, reg s .x2 + 56, 8)]
    | 124 => [(.read, reg s .x2 + 64, 8)]
    | 126 => [(.read, reg s .x2 + 72, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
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

def retire : SailM Bool :=
  retireFetched (fun inst => Quic.HeapFree.RISCV64.executeLeaf (expand inst))

inductive Steps (wrapper : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Steps wrapper [] s s
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : Steps wrapper events u t) :
      Steps wrapper (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t

end Quic.RefAcked.RISCV64
