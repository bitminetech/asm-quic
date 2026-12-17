import Expected.QuicShellSendPlan
import Expected.QuicShellInitRISCV64
import Models.RISCV64Resident

noncomputable section
namespace Quic.ShellUDP.RISCV64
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
  match r, i with
  | .send, 0 => return ⟨pc,2,[]⟩
  | .send, 2 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+0,8)]⟩
  | .send, 4 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+8,8)]⟩
  | .send, 6 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+16,8)]⟩
  | .send, 8 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+24,8)]⟩
  | .send, 10 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+32,8)]⟩
  | .send, 12 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+40,8)]⟩
  | .send, 14 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+48,8)]⟩
  | .send, 16 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+56,8)]⟩
  | .send, 18 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+64,8)]⟩
  | .send, 20 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+72,8)]⟩
  | .send, 22 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+80,8)]⟩
  | .send, 24 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+88,8)]⟩
  | .send, 26 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+96,8)]⟩
  | .send, 28 => return ⟨pc,2,[]⟩
  | .send, 30 => return ⟨pc,4,[(.read,(← s.regs.get? .x11)+8,8)]⟩
  | .send, 34 => return ⟨pc,4,[]⟩
  | .send, 38 => return ⟨pc,4,[(.read,(← s.regs.get? .x11)+16,8)]⟩
  | .send, 42 => return ⟨pc,4,[]⟩
  | .send, 46 => return ⟨pc,4,[]⟩
  | .send, 50 => return ⟨pc,2,[]⟩
  | .send, 52 => return ⟨pc,4,[(.read,(← s.regs.get? .x20)+0,8)]⟩
  | .send, 56 => return ⟨pc,2,[]⟩
  | .send, 58 => return ⟨pc,4,[(.read,(← s.regs.get? .x20)+8,8)]⟩
  | .send, 62 => return ⟨pc,2,[]⟩
  | .send, 64 => return ⟨pc,4,[]⟩
  | .send, 68 => return ⟨pc,4,[(.read,(← s.regs.get? .x20)+16,8)]⟩
  | .send, 72 => return ⟨pc,4,[(.read,(← s.regs.get? .x9)+8,8)]⟩
  | .send, 76 => return ⟨pc,4,[]⟩
  | .send, 80 => return ⟨pc,4,[]⟩
  | .send, 84 => return ⟨pc,4,[]⟩
  | .send, 88 => return ⟨pc,2,[]⟩
  | .send, 90 => return ⟨pc,4,[(.read,(← s.regs.get? .x21)+16,8)]⟩
  | .send, 94 => return ⟨pc,4,[]⟩
  | .send, 98 => return ⟨pc,2,[]⟩
  | .send, 100 => return ⟨pc,2,[]⟩
  | .send, 102 => return ⟨pc,4,[]⟩
  | .send, 106 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+144,8)]⟩
  | .send, 108 => return ⟨pc,2,[]⟩
  | .send, 110 => return ⟨pc,4,[]⟩
  | .send, 114 => return ⟨pc,4,[(.read,(← s.regs.get? .x20)+56,8)]⟩
  | .send, 118 => return ⟨pc,4,[]⟩
  | .send, 122 => return ⟨pc,2,[]⟩
  | .send, 124 => return ⟨pc,4,[]⟩
  | .send, 128 => return ⟨pc,4,[]⟩
  | .send, 132 => return ⟨pc,2,[]⟩
  | .send, 134 => return ⟨pc,2,[]⟩
  | .send, 136 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+0,8)]⟩
  | .send, 138 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+8,8)]⟩
  | .send, 140 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+16,8)]⟩
  | .send, 142 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+24,8)]⟩
  | .send, 144 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+32,8)]⟩
  | .send, 146 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+40,8)]⟩
  | .send, 148 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+48,8)]⟩
  | .send, 150 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+56,8)]⟩
  | .send, 152 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+64,8)]⟩
  | .send, 154 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+72,8)]⟩
  | .send, 156 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+80,8)]⟩
  | .send, 158 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+88,8)]⟩
  | .send, 160 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+96,8)]⟩
  | .send, 162 => return ⟨pc,2,[]⟩
  | .send, 164 => return ⟨pc,2,[]⟩
  | _, _ => none

def observe (r : Routine) (p : Key) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  observeAt r s pc (pc-p.entry).toNat

def service (s : RAMMachine) (pc : Address) : Option (Move RAMMachine) := do
  let .ok (.F_Base word) u := (fetch ()).run s | none
  let .ok (.ECALL ()) _ := (encdec_backwards word).run u | none
  return .native (some ⟨pc,4,[]⟩) .kernel

def traps : Routine → List Nat
  | .send => [128]
  | .receive => []

def advance (r : Routine) (p : Key) (s : RAMMachine) : Option (Move RAMMachine) := do
  let pc ← s.regs.get? .PC
  if pc == (image r .linuxRV).adapter + p.slide then return .native none .adapter
  if (pc-p.entry).toNat ∈ traps r then return ← service s pc
  let e ← observe r p s
  let .ok true t := (retireFetched executeSite).run s | none
  return .cpu e t

end Quic.ShellUDP.RISCV64
