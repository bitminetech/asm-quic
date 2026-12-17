import Expected.QuicShellTimePlan
import Expected.QuicShellInitRISCV64
import Models.RISCV64Resident

noncomputable section
namespace Quic.ShellTime.RISCV64
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

def expand (instr : instruction) : ExecutionResult :=
  match instr with
  | .C_ADDI (imm,dst) => execute_C_ADDI imm dst
  | .C_LUI (imm,dst) => execute_C_LUI imm dst
  | .C_ADD (dst,src) => execute_C_ADD dst src
  | .C_J imm => execute_C_J imm
  | _ => Quic.ShellInit.RISCV64.expand instr

def executeScalar (instr : instruction) : SailM ExecutionResult :=
  match instr with
  | .UTYPE (imm,dst,op) => execute_UTYPE imm dst op
  | .SHIFTIOP (imm,src,dst,op) => execute_SHIFTIOP imm src dst op
  | .MUL (y,x,d,op) => execute_MUL y x d op
  | .DIV (y,x,d,u) => execute_DIV y x d u
  | .REM (y,x,d,u) => execute_REM y x d u
  | _ => Quic.ShellInit.RISCV64.executeScalar instr

def executeSite (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | .ExecuteAs scalar => executeScalar scalar
  | other => pure other

def observeAt (r : Routine) (s : RAMMachine) (pc : Address) (i : Nat) : Option Event := do
  if 2 ≤ i ∧ i < 28 then
    return ⟨pc,2,[(.write,plus (← s.regs.get? .x2) (4*(i-2)),8)]⟩
  if r = .clock ∧ 154 ≤ i ∧ i < 180 then
    return ⟨pc,2,[(.read,plus (← s.regs.get? .x2) (4*(i-154)),8)]⟩
  match r, i with
  | .clock, 0 => return ⟨pc,2,[]⟩
  | .clock, 28 => return ⟨pc,2,[]⟩
  | .clock, 30 => return ⟨pc,2,[]⟩
  | .clock, 32 => return ⟨pc,2,[]⟩
  | .clock, 34 => return ⟨pc,4,[]⟩
  | .clock, 38 => return ⟨pc,4,[]⟩
  | .clock, 42 => return ⟨pc,2,[]⟩
  | .clock, 44 => return ⟨pc,2,[]⟩
  | .clock, 46 => return ⟨pc,4,[]⟩
  | .clock, 50 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+112,8)]⟩
  | .clock, 52 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+120,8)]⟩
  | .clock, 54 => return ⟨pc,4,[]⟩
  | .clock, 58 => return ⟨pc,4,[]⟩
  | .clock, 62 => return ⟨pc,4,[]⟩
  | .clock, 66 => return ⟨pc,4,[]⟩
  | .clock, 70 => return ⟨pc,4,[]⟩
  | .clock, 74 => return ⟨pc,2,[]⟩
  | .clock, 76 => return ⟨pc,4,[(.write,(← s.regs.get? .x9)+0,8)]⟩
  | .clock, 80 => return ⟨pc,2,[]⟩
  | .clock, 82 => return ⟨pc,2,[]⟩
  | .clock, 84 => return ⟨pc,4,[]⟩
  | .clock, 88 => return ⟨pc,4,[]⟩
  | .clock, 92 => return ⟨pc,2,[]⟩
  | .clock, 94 => return ⟨pc,2,[]⟩
  | .clock, 96 => return ⟨pc,4,[]⟩
  | .clock, 100 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+112,8)]⟩
  | .clock, 102 => return ⟨pc,4,[(.write,(← s.regs.get? .x9)+8,8)]⟩
  | .clock, 106 => return ⟨pc,2,[]⟩
  | .clock, 108 => return ⟨pc,4,[]⟩
  | .clock, 112 => return ⟨pc,4,[]⟩
  | .clock, 116 => return ⟨pc,4,[]⟩
  | .clock, 120 => return ⟨pc,2,[]⟩
  | .clock, 122 => return ⟨pc,4,[]⟩
  | .clock, 126 => return ⟨pc,4,[]⟩
  | .clock, 130 => return ⟨pc,2,[]⟩
  | .clock, 132 => return ⟨pc,4,[]⟩
  | .clock, 136 => return ⟨pc,4,[]⟩
  | .clock, 140 => return ⟨pc,4,[]⟩
  | .clock, 144 => return ⟨pc,2,[]⟩
  | .clock, 146 => return ⟨pc,2,[]⟩
  | .clock, 148 => return ⟨pc,2,[]⟩
  | .clock, 150 => return ⟨pc,2,[]⟩
  | .clock, 152 => return ⟨pc,2,[]⟩
  | .clock, 180 => return ⟨pc,2,[]⟩
  | .clock, 182 => return ⟨pc,2,[]⟩
  | .wait, 0 => return ⟨pc,2,[]⟩
  | .wait, 28 => return ⟨pc,2,[]⟩
  | .wait, 30 => return ⟨pc,4,[(.read,(← s.regs.get? .x11)+0,8)]⟩
  | .wait, 34 => return ⟨pc,2,[]⟩
  | .wait, 36 => return ⟨pc,2,[]⟩
  | .wait, 38 => return ⟨pc,4,[]⟩
  | .wait, 42 => return ⟨pc,4,[]⟩
  | .wait, 46 => return ⟨pc,2,[]⟩
  | .wait, 48 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+160,8)]⟩
  | .wait, 50 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+168,8)]⟩
  | .wait, 52 => return ⟨pc,4,[]⟩
  | .wait, 56 => return ⟨pc,4,[]⟩
  | .wait, 60 => return ⟨pc,4,[]⟩
  | .wait, 64 => return ⟨pc,4,[]⟩
  | .wait, 68 => return ⟨pc,4,[]⟩
  | .wait, 72 => return ⟨pc,2,[]⟩
  | .wait, 74 => return ⟨pc,4,[]⟩
  | .wait, 78 => return ⟨pc,4,[]⟩
  | .wait, 82 => return ⟨pc,2,[]⟩
  | .wait, 84 => return ⟨pc,4,[]⟩
  | .wait, 88 => return ⟨pc,4,[]⟩
  | .wait, 92 => return ⟨pc,4,[]⟩
  | .wait, 96 => return ⟨pc,2,[]⟩
  | .wait, 98 => return ⟨pc,4,[]⟩
  | .wait, 102 => return ⟨pc,4,[]⟩
  | .wait, 106 => return ⟨pc,4,[]⟩
  | .wait, 110 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+144,8)]⟩
  | .wait, 112 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+152,8)]⟩
  | .wait, 114 => return ⟨pc,4,[(.read,(← s.regs.get? .x9)+8,8)]⟩
  | .wait, 118 => return ⟨pc,2,[]⟩
  | .wait, 120 => return ⟨pc,4,[]⟩
  | .wait, 124 => return ⟨pc,4,[]⟩
  | .wait, 128 => return ⟨pc,4,[]⟩
  | .wait, 132 => return ⟨pc,2,[]⟩
  | .wait, 134 => return ⟨pc,4,[(.read,(← s.regs.get? .x5)+16,8)]⟩
  | .wait, 138 => return ⟨pc,4,[]⟩
  | .wait, 142 => return ⟨pc,4,[]⟩
  | .wait, 146 => return ⟨pc,2,[]⟩
  | .wait, 148 => return ⟨pc,4,[(.write,(← s.regs.get? .x6)+0,4)]⟩
  | .wait, 152 => return ⟨pc,2,[]⟩
  | .wait, 154 => return ⟨pc,4,[(.write,(← s.regs.get? .x6)+4,4)]⟩
  | .wait, 158 => return ⟨pc,2,[]⟩
  | .wait, 160 => return ⟨pc,2,[]⟩
  | .wait, 162 => return ⟨pc,2,[]⟩
  | .wait, 164 => return ⟨pc,2,[]⟩
  | .wait, 166 => return ⟨pc,2,[]⟩
  | .wait, 168 => return ⟨pc,2,[]⟩
  | .wait, 170 => return ⟨pc,2,[]⟩
  | .wait, 172 => return ⟨pc,4,[]⟩
  | .wait, 176 => return ⟨pc,4,[]⟩
  | .wait, 180 => return ⟨pc,2,[]⟩
  | .wait, 182 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+0,8)]⟩
  | .wait, 184 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+8,8)]⟩
  | .wait, 186 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+16,8)]⟩
  | .wait, 188 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+24,8)]⟩
  | .wait, 190 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+32,8)]⟩
  | .wait, 192 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+40,8)]⟩
  | .wait, 194 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+48,8)]⟩
  | .wait, 196 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+56,8)]⟩
  | .wait, 198 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+64,8)]⟩
  | .wait, 200 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+72,8)]⟩
  | .wait, 202 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+80,8)]⟩
  | .wait, 204 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+88,8)]⟩
  | .wait, 206 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+96,8)]⟩
  | .wait, 208 => return ⟨pc,2,[]⟩
  | .wait, 210 => return ⟨pc,2,[]⟩
  | _, _ => none

def observe (r : Routine) (p : Key) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  observeAt r s pc (pc-p.entry).toNat

def service (s : RAMMachine) (pc : Address) : Option (Move RAMMachine) := do
  let .ok (.F_Base word) u := (fetch ()).run s | none
  let .ok (.ECALL ()) _ := (encdec_backwards word).run u | none
  return .native (some ⟨pc,4,[]⟩) .kernel

def traps : Routine → List Nat
  | .clock => [38, 88, 136]
  | .wait => [42, 176]

def advance (r : Routine) (p : Key) (s : RAMMachine) : Option (Move RAMMachine) := do
  let pc ← s.regs.get? .PC
  if (pc-p.entry).toNat ∈ traps r then return ← service s pc
  let e ← observe r p s
  let .ok true t := (retireFetched executeSite).run s | none
  return .cpu e t

end Quic.ShellTime.RISCV64
