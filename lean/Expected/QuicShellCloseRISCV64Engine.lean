import Expected.QuicShellClosePlan
import Expected.QuicShellInitRISCV64
import Models.RISCV64Resident

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address

def executeSite (instr : instruction) : SailM ExecutionResult :=
  match instr with
  | .C_ADDI (imm,dst) =>
    match execute_C_ADDI imm dst with
    | .ExecuteAs scalar => Quic.ShellInit.RISCV64.executeScalar scalar
    | other => pure other
  | _ => Quic.ShellInit.RISCV64.executeSite instr

def observe (p : Key) (s : RAMMachine) : Option Event := do
  let pc ← s.regs.get? .PC
  let i := (pc-p.entry).toNat
  if 2 ≤ i ∧ i < 28 then
    return ⟨pc,2,[(.write,plus (← s.regs.get? .x2) (4*(i-2)),8)]⟩
  if 74 ≤ i ∧ i < 100 then
    return ⟨pc,2,[(.read,plus (← s.regs.get? .x2) (4*(i-74)),8)]⟩
  if i = 30 then return ⟨pc,4,[(.read,(← s.regs.get? .x9)+8,8)]⟩
  if i = 42 then return ⟨pc,4,[(.read,← s.regs.get? .x19,8)]⟩
  if i = 54 then return ⟨pc,4,[(.write,(← s.regs.get? .x19)+8,8)]⟩
  if i = 68 then return ⟨pc,4,[(.write,(← s.regs.get? .x9)+8,8)]⟩
  return ⟨pc,if i = 0 ∨ i = 28 ∨ i = 62 ∨ 72 ≤ i then 2 else 4,[]⟩

/-- The user-mode boundary starts at a fetched and decoded ECALL.
    The Linux profile excludes kernel-internal execution. -/
def service (s : RAMMachine) (pc : Address) : Option (Move RAMMachine) := do
  let .ok (.F_Base word) u := (fetch ()).run s | none
  let .ok (.ECALL ()) v := (encdec_backwards word).run u | none
  let nr ← v.regs.get? .x17
  guard (nr == 57)
  return .native (some ⟨pc,4,[]⟩) (.close (← v.regs.get? .x10))

def advance (p : Key) (s : RAMMachine) : Option (Move RAMMachine) := do
  let pc ← s.regs.get? .PC
  if pc = plus p.entry 50 then return ← service s pc
  let e ← observe p s
  let .ok true t := (retireFetched executeSite).run s | none
  return .cpu e t

def Ready (p : Key) (s : RAMMachine) (q : Request) : Prop :=
  s.regs.get? .PC = some (plus p.entry 50) ∧
  s.regs.get? .cur_privilege = some .User ∧ s.regs.get? .x17 = some 57 ∧
  ∃ fd, s.regs.get? .x10 = some fd ∧ q = .close fd ∧ fd.toNat < 2^31

def resume (p : Key) (s : RAMMachine) (v : Word) :=
  put (put (put s .x10 v) .nextPC (plus p.entry 54)) .PC (plus p.entry 54)

def engine (p : Key) : Engine RAMMachine where
  pc := fun s => s.regs.get? .PC
  step := advance p
  ready := Ready p
  reply := fun s _ v t => t = resume p s v

end Quic.ShellClose.RISCV64
