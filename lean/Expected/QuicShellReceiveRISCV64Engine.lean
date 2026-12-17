import Expected.QuicShellReceivePlan
import Expected.QuicShellInitRISCV64
import Models.RISCV64Resident

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

def expand (instr : instruction) : ExecutionResult :=
  match instr with
  | .C_SWSP (imm,src) => execute_C_SWSP imm src
  | .C_SLLI (imm,dst) => execute_C_SLLI imm dst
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
  match r, i with
  | .receive, 0 => return ⟨pc,2,[]⟩
  | .receive, 2 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+0,8)]⟩
  | .receive, 4 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+8,8)]⟩
  | .receive, 6 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+16,8)]⟩
  | .receive, 8 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+24,8)]⟩
  | .receive, 10 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+32,8)]⟩
  | .receive, 12 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+40,8)]⟩
  | .receive, 14 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+48,8)]⟩
  | .receive, 16 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+56,8)]⟩
  | .receive, 18 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+64,8)]⟩
  | .receive, 20 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+72,8)]⟩
  | .receive, 22 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+80,8)]⟩
  | .receive, 24 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+88,8)]⟩
  | .receive, 26 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+96,8)]⟩
  | .receive, 28 => return ⟨pc,2,[]⟩
  | .receive, 30 => return ⟨pc,2,[]⟩
  | .receive, 32 => return ⟨pc,2,[]⟩
  | .receive, 34 => return ⟨pc,4,[(.read,(← s.regs.get? .x9)+8,8)]⟩
  | .receive, 38 => return ⟨pc,4,[]⟩
  | .receive, 42 => return ⟨pc,4,[]⟩
  | .receive, 46 => return ⟨pc,4,[]⟩
  | .receive, 50 => return ⟨pc,2,[]⟩
  | .receive, 52 => return ⟨pc,4,[(.read,(← s.regs.get? .x5)+16,8)]⟩
  | .receive, 56 => return ⟨pc,4,[(.read,(← s.regs.get? .x18)+0,8)]⟩
  | .receive, 60 => return ⟨pc,4,[(.read,(← s.regs.get? .x18)+16,8)]⟩
  | .receive, 64 => return ⟨pc,4,[(.read,(← s.regs.get? .x18)+8,8)]⟩
  | .receive, 68 => return ⟨pc,2,[]⟩
  | .receive, 70 => return ⟨pc,4,[]⟩
  | .receive, 74 => return ⟨pc,2,[]⟩
  | .receive, 76 => return ⟨pc,4,[]⟩
  | .receive, 80 => return ⟨pc,4,[]⟩
  | .receive, 84 => return ⟨pc,2,[]⟩
  | .receive, 86 => return ⟨pc,4,[]⟩
  | .receive, 90 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+144,4)]⟩
  | .receive, 92 => return ⟨pc,2,[]⟩
  | .receive, 94 => return ⟨pc,4,[]⟩
  | .receive, 98 => return ⟨pc,2,[]⟩
  | .receive, 100 => return ⟨pc,2,[]⟩
  | .receive, 102 => return ⟨pc,4,[]⟩
  | .receive, 106 => return ⟨pc,2,[]⟩
  | .receive, 108 => return ⟨pc,2,[]⟩
  | .receive, 110 => return ⟨pc,4,[]⟩
  | .receive, 114 => return ⟨pc,4,[]⟩
  | .receive, 118 => return ⟨pc,2,[]⟩
  | .receive, 120 => return ⟨pc,2,[]⟩
  | .receive, 122 => return ⟨pc,4,[]⟩
  | .receive, 126 => return ⟨pc,4,[(.write,(← s.regs.get? .x21)+56,8)]⟩
  | .receive, 130 => return ⟨pc,4,[]⟩
  | .receive, 134 => return ⟨pc,4,[]⟩
  | .receive, 138 => return ⟨pc,4,[(.write,(← s.regs.get? .x21)+0,8)]⟩
  | .receive, 142 => return ⟨pc,2,[]⟩
  | .receive, 144 => return ⟨pc,4,[(.write,(← s.regs.get? .x21)+8,8)]⟩
  | .receive, 148 => return ⟨pc,4,[(.write,(← s.regs.get? .x21)+16,8)]⟩
  | .receive, 152 => return ⟨pc,4,[(.read,(← s.regs.get? .x18)+16,8)]⟩
  | .receive, 156 => return ⟨pc,2,[]⟩
  | .receive, 158 => return ⟨pc,4,[(.write,(← s.regs.get? .x18)+16,8)]⟩
  | .receive, 162 => return ⟨pc,4,[]⟩
  | .receive, 166 => return ⟨pc,2,[]⟩
  | .receive, 168 => return ⟨pc,4,[]⟩
  | .receive, 172 => return ⟨pc,2,[]⟩
  | .receive, 174 => return ⟨pc,2,[]⟩
  | .receive, 176 => return ⟨pc,2,[]⟩
  | .receive, 178 => return ⟨pc,2,[]⟩
  | .receive, 180 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+0,8)]⟩
  | .receive, 182 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+8,8)]⟩
  | .receive, 184 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+16,8)]⟩
  | .receive, 186 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+24,8)]⟩
  | .receive, 188 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+32,8)]⟩
  | .receive, 190 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+40,8)]⟩
  | .receive, 192 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+48,8)]⟩
  | .receive, 194 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+56,8)]⟩
  | .receive, 196 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+64,8)]⟩
  | .receive, 198 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+72,8)]⟩
  | .receive, 200 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+80,8)]⟩
  | .receive, 202 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+88,8)]⟩
  | .receive, 204 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+96,8)]⟩
  | .receive, 206 => return ⟨pc,2,[]⟩
  | .receive, 208 => return ⟨pc,2,[]⟩
  | _, _ => none

def observe (r : Routine) (p : Key) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  observeAt r s pc (pc-p.entry).toNat

def service (s : RAMMachine) (pc : Address) : Option (Move RAMMachine) := do
  let .ok (.F_Base word) u := (fetch ()).run s | none
  let .ok (.ECALL ()) _ := (encdec_backwards word).run u | none
  return .native (some ⟨pc,4,[]⟩) .kernel

def traps : Routine → List Nat
  | .receive => [114]
  | .send => []

def advance (r : Routine) (p : Key) (s : RAMMachine) : Option (Move RAMMachine) := do
  let pc ← s.regs.get? .PC
  if pc == (image r .linuxRV).adapter + p.slide then return .native none .adapter
  if (pc-p.entry).toNat ∈ traps r then return ← service s pc
  let e ← observe r p s
  let .ok true t := (retireFetched executeSite).run s | none
  return .cpu e t

end Quic.ShellUDP.Receive.RISCV64
