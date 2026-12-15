import Expected.QuicStreamAckedRISCV64Image

noncomputable section

namespace Quic.StreamAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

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
    | 26 => [(.write, reg s .x2 + 104, 8)]
    | 32 => [(.read, reg s .x11 + 8, 8)]
    | 36 => [(.read, reg s .x11 + 16, 8)]
    | 42 => [(.read, reg s .x11 + 24, 8)]
    | 44 => [(.read, reg s .x8 + 48, 8)]
    | 64 => [(.write, reg s .x8 + 48, 8)]
    | 70 => [(.read, reg s .x8 + 200, 8)]
    | 74 => [(.write, reg s .x8 + 200, 8)]
    | 80 => [(.write, reg s .x2 + 80, 8)]
    | 82 => [(.write, reg s .x2 + 88, 8)]
    | 86 => [(.write, reg s .x2 + 96, 8)]
    | 100 => [(.read, reg s .x8 + 112, 8)]
    | 110 => [(.write, reg s .x8 + 112, 8)]
    | 116 => [(.read, reg s .x8 + 288, 8)]
    | 126 => [(.read, reg s .x8 + 296, 8)]
    | 132 => [(.write, reg s .x8 + 200, 1)]
    | 156 => [(.write, reg s .x2 + 80, 8)]
    | 158 => [(.write, reg s .x2 + 88, 8)]
    | 160 => [(.write, reg s .x2 + 96, 8)]
    | 180 => [(.read, reg s .x2, 8)]
    | 182 => [(.read, reg s .x2 + 8, 8)]
    | 184 => [(.read, reg s .x2 + 16, 8)]
    | 186 => [(.read, reg s .x2 + 24, 8)]
    | 188 => [(.read, reg s .x2 + 32, 8)]
    | 190 => [(.read, reg s .x2 + 40, 8)]
    | 192 => [(.read, reg s .x2 + 48, 8)]
    | 194 => [(.read, reg s .x2 + 56, 8)]
    | 196 => [(.read, reg s .x2 + 64, 8)]
    | 198 => [(.read, reg s .x2 + 72, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_OR (dst, src) => execute_C_OR dst src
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

end Quic.StreamAcked.RISCV64
