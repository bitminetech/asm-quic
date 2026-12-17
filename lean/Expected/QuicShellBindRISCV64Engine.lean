import Expected.QuicShellBindPath
import Expected.QuicShellInitRISCV64
import Models.RISCV64Resident

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64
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
  | .bind, 0 => return ⟨pc,2,[]⟩
  | .bind, 2 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+0,8)]⟩
  | .bind, 4 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+8,8)]⟩
  | .bind, 6 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+16,8)]⟩
  | .bind, 8 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+24,8)]⟩
  | .bind, 10 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+32,8)]⟩
  | .bind, 12 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+40,8)]⟩
  | .bind, 14 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+48,8)]⟩
  | .bind, 16 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+56,8)]⟩
  | .bind, 18 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+64,8)]⟩
  | .bind, 20 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+72,8)]⟩
  | .bind, 22 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+80,8)]⟩
  | .bind, 24 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+88,8)]⟩
  | .bind, 26 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+96,8)]⟩
  | .bind, 28 => return ⟨pc,2,[]⟩
  | .bind, 30 => return ⟨pc,2,[]⟩
  | .bind, 32 => return ⟨pc,2,[]⟩
  | .bind, 34 => return ⟨pc,4,[(.read,(← s.regs.get? .x9)+8,8)]⟩
  | .bind, 38 => return ⟨pc,2,[]⟩
  | .bind, 40 => return ⟨pc,2,[]⟩
  | .bind, 42 => return ⟨pc,4,[]⟩
  | .bind, 46 => return ⟨pc,2,[]⟩
  | .bind, 48 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+0,8)]⟩
  | .bind, 52 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+8,8)]⟩
  | .bind, 56 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+16,8)]⟩
  | .bind, 60 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+24,8)]⟩
  | .bind, 64 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+32,8)]⟩
  | .bind, 68 => return ⟨pc,4,[(.read,(← s.regs.get? .x18)+0,8)]⟩
  | .bind, 72 => return ⟨pc,2,[]⟩
  | .bind, 74 => return ⟨pc,2,[]⟩
  | .bind, 76 => return ⟨pc,4,[]⟩
  | .bind, 80 => return ⟨pc,2,[]⟩
  | .bind, 82 => return ⟨pc,4,[]⟩
  | .bind, 86 => return ⟨pc,4,[]⟩
  | .bind, 90 => return ⟨pc,2,[]⟩
  | .bind, 92 => return ⟨pc,4,[]⟩
  | .bind, 96 => return ⟨pc,4,[]⟩
  | .bind, 100 => return ⟨pc,2,[]⟩
  | .bind, 102 => return ⟨pc,2,[]⟩
  | .bind, 104 => return ⟨pc,4,[]⟩
  | .bind, 108 => return ⟨pc,2,[]⟩
  | .bind, 110 => return ⟨pc,4,[(.read,(← s.regs.get? .x18)+0,8)]⟩
  | .bind, 114 => return ⟨pc,2,[]⟩
  | .bind, 116 => return ⟨pc,4,[]⟩
  | .bind, 120 => return ⟨pc,2,[]⟩
  | .bind, 122 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+152,4)]⟩
  | .bind, 124 => return ⟨pc,2,[]⟩
  | .bind, 126 => return ⟨pc,4,[]⟩
  | .bind, 130 => return ⟨pc,2,[]⟩
  | .bind, 132 => return ⟨pc,2,[]⟩
  | .bind, 134 => return ⟨pc,2,[]⟩
  | .bind, 136 => return ⟨pc,4,[]⟩
  | .bind, 140 => return ⟨pc,4,[]⟩
  | .bind, 144 => return ⟨pc,2,[]⟩
  | .bind, 146 => return ⟨pc,4,[]⟩
  | .bind, 150 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+152,4)]⟩
  | .bind, 152 => return ⟨pc,2,[]⟩
  | .bind, 154 => return ⟨pc,2,[]⟩
  | .bind, 156 => return ⟨pc,2,[]⟩
  | .bind, 158 => return ⟨pc,2,[]⟩
  | .bind, 160 => return ⟨pc,2,[]⟩
  | .bind, 162 => return ⟨pc,4,[]⟩
  | .bind, 166 => return ⟨pc,4,[]⟩
  | .bind, 170 => return ⟨pc,2,[]⟩
  | .bind, 172 => return ⟨pc,2,[]⟩
  | .bind, 174 => return ⟨pc,2,[]⟩
  | .bind, 176 => return ⟨pc,2,[]⟩
  | .bind, 178 => return ⟨pc,2,[]⟩
  | .bind, 180 => return ⟨pc,4,[]⟩
  | .bind, 184 => return ⟨pc,4,[]⟩
  | .bind, 188 => return ⟨pc,2,[]⟩
  | .bind, 190 => return ⟨pc,2,[]⟩
  | .bind, 192 => return ⟨pc,2,[]⟩
  | .bind, 194 => return ⟨pc,4,[]⟩
  | .bind, 198 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+144,8)]⟩
  | .bind, 200 => return ⟨pc,2,[]⟩
  | .bind, 202 => return ⟨pc,2,[]⟩
  | .bind, 204 => return ⟨pc,4,[]⟩
  | .bind, 208 => return ⟨pc,4,[]⟩
  | .bind, 212 => return ⟨pc,2,[]⟩
  | .bind, 214 => return ⟨pc,2,[]⟩
  | .bind, 216 => return ⟨pc,4,[]⟩
  | .bind, 220 => return ⟨pc,4,[]⟩
  | .bind, 224 => return ⟨pc,2,[(.write,(← s.regs.get? .x2)+144,4)]⟩
  | .bind, 226 => return ⟨pc,2,[]⟩
  | .bind, 228 => return ⟨pc,2,[]⟩
  | .bind, 230 => return ⟨pc,2,[]⟩
  | .bind, 232 => return ⟨pc,4,[]⟩
  | .bind, 236 => return ⟨pc,4,[]⟩
  | .bind, 240 => return ⟨pc,2,[]⟩
  | .bind, 242 => return ⟨pc,2,[]⟩
  | .bind, 244 => return ⟨pc,4,[]⟩
  | .bind, 248 => return ⟨pc,4,[(.read,(← s.regs.get? .x9)+8,8)]⟩
  | .bind, 252 => return ⟨pc,4,[]⟩
  | .bind, 256 => return ⟨pc,4,[]⟩
  | .bind, 260 => return ⟨pc,2,[]⟩
  | .bind, 262 => return ⟨pc,2,[]⟩
  | .bind, 264 => return ⟨pc,4,[(.write,(← s.regs.get? .x21)+0,8)]⟩
  | .bind, 268 => return ⟨pc,4,[]⟩
  | .bind, 272 => return ⟨pc,2,[]⟩
  | .bind, 274 => return ⟨pc,4,[]⟩
  | .bind, 278 => return ⟨pc,4,[(.read,(← s.regs.get? .x9)+8,8)]⟩
  | .bind, 282 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+0,8)]⟩
  | .bind, 286 => return ⟨pc,2,[]⟩
  | .bind, 288 => return ⟨pc,4,[(.write,(← s.regs.get? .x9)+8,8)]⟩
  | .bind, 292 => return ⟨pc,4,[]⟩
  | .bind, 296 => return ⟨pc,2,[]⟩
  | .bind, 298 => return ⟨pc,4,[]⟩
  | .bind, 302 => return ⟨pc,2,[]⟩
  | .bind, 304 => return ⟨pc,2,[]⟩
  | .bind, 306 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+8,8)]⟩
  | .bind, 310 => return ⟨pc,2,[]⟩
  | .bind, 312 => return ⟨pc,4,[]⟩
  | .bind, 316 => return ⟨pc,4,[]⟩
  | .bind, 320 => return ⟨pc,4,[(.write,(← s.regs.get? .x19)+16,8)]⟩
  | .bind, 324 => return ⟨pc,2,[]⟩
  | .bind, 326 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+0,8)]⟩
  | .bind, 328 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+8,8)]⟩
  | .bind, 330 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+16,8)]⟩
  | .bind, 332 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+24,8)]⟩
  | .bind, 334 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+32,8)]⟩
  | .bind, 336 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+40,8)]⟩
  | .bind, 338 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+48,8)]⟩
  | .bind, 340 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+56,8)]⟩
  | .bind, 342 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+64,8)]⟩
  | .bind, 344 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+72,8)]⟩
  | .bind, 346 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+80,8)]⟩
  | .bind, 348 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+88,8)]⟩
  | .bind, 350 => return ⟨pc,2,[(.read,(← s.regs.get? .x2)+96,8)]⟩
  | .bind, 352 => return ⟨pc,2,[]⟩
  | .bind, 354 => return ⟨pc,2,[]⟩
  | _, _ => none

def observe (r : Routine) (p : Key) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  observeAt r s pc (pc-p.entry).toNat

def service (s : RAMMachine) (pc : Address) : Option (Move RAMMachine) := do
  let .ok (.F_Base word) u := (fetch ()).run s | none
  let .ok (.ECALL ()) _ := (encdec_backwards word).run u | none
  return .native (some ⟨pc,4,[]⟩) .kernel

def traps : Routine → List Nat
  | .bind => [96, 140, 166, 184, 208, 236, 316]

def advance (r : Routine) (p : Key) (s : RAMMachine) : Option (Move RAMMachine) := do
  let pc ← s.regs.get? .PC
  if let some port := gate .linuxRV p pc then return .native none port
  if (pc-p.entry).toNat ∈ traps r then return ← service s pc
  let e ← observe r p s
  let .ok true t := (retireFetched executeSite).run s | none
  return .cpu e t

end Quic.ShellUDP.Bind.RISCV64
