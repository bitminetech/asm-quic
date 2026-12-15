import Expected.QuicStreamResetLocalLinked
import Expected.QuicStreamDropRISCV64Complete

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

def halfword (off : Nat) : BitVec 16 :=
  let text := image .linuxRV
  text[off + 1]!.toBitVec ++ text[off]!.toBitVec

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (halfword off) then 4 else 2

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, fetchWidth pc off, match off with
    | 2 => [(.write, reg s .x2 + 8, 8)]
    | 4 => [(.read, reg s .x11, 8)]
    | 8 => [(.read, reg s .x12, 8)]
    | 10 => [(.write, reg s .x13 + 64, 8)]
    | 12 => [(.read, reg s .x13 + 48, 8)]
    | 56 => [(.write, reg s .x13 + 48, 8)]
    | 66 => [(.read, reg s .x2 + 8, 8)]
    | _ => []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LUI (imm,dst) => execute_C_LUI imm dst
    | .C_SLLI (imm,dst) => execute_C_SLLI imm dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs decoded => decoded
  | _ => StreamDrop.RISCV64.expand inst

def executeLeaf (inst : instruction) : SailM ExecutionResult :=
  match expand inst with
  | .UTYPE (imm,dst,op) => execute_UTYPE imm dst op
  | decoded => Quic.HeapFree.RISCV64.executeLeaf decoded

def retire : SailM Bool := retireFetched executeLeaf

inductive Steps (wrapper : Address) : List Event → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Steps wrapper [] s s
  | wrapper {s u t : RAMMachine} {off : Nat} {events : List Event}
      (site : off ∈ rvSites)
      (pc : s.regs.get? .PC = some (wrapper + BitVec.ofNat 64 off))
      (executed : retire.run s = .ok true u)
      (tail : Steps wrapper events u t) :
      Steps wrapper (observe (wrapper + BitVec.ofNat 64 off) off s :: events) s t

end Quic.StreamResetLocal.RISCV64
