import Models.RISCV64LinuxRAM
import Expected.QuicDetectLossArtifact

noncomputable section

namespace Quic.DetectLoss.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Expected (MachineEvent Word)

def bytes := Artifact.rvImage ++ Artifact.fetchPadding .linuxRV
def offsets := Artifact.offsets .linuxRV
def halfword (off : Nat) : BitVec 16 := bytes[off + 1]!.toBitVec ++ bytes[off]!.toBitVec
def width (off : Nat) : Nat := if halfword off &&& 3 = 3 then 4 else 2

private abbrev r : BitVec 5 → regidx := .Regidx
private def expanded (rs : BitVec 3) : regidx := r (rs.zeroExtend 5 + 8)

/-- Compressed opcodes use their scalar expansions and the pinned Sail
handlers. The retirement wrapper still fetches the original compressed bytes. -/
def scalar : instruction → instruction
  | .C_ADDI16SP i => .ITYPE ((i.signExtend 12) <<< 4, r 2, r 2, .ADDI)
  | .C_ADDI (i, rd) => .ITYPE (i.signExtend 12, rd, rd, .ADDI)
  | .C_LI (i, rd) => .ITYPE (i.signExtend 12, r 0, rd, .ADDI)
  | .C_LUI (i, rd) => .UTYPE (i.signExtend 20, rd, .LUI)
  | .C_MV (rd, rs) => .RTYPE (rs, r 0, rd, .ADD)
  | .C_ADD (rd, rs) => .RTYPE (rs, rd, rd, .ADD)
  | .C_SUB (.Cregidx rd, .Cregidx rs) => .RTYPE (expanded rs, expanded rd, expanded rd, .SUB)
  | .C_AND (.Cregidx rd, .Cregidx rs) => .RTYPE (expanded rs, expanded rd, expanded rd, .AND)
  | .C_ANDI (i, .Cregidx rd) => .ITYPE (i.signExtend 12, expanded rd, expanded rd, .ANDI)
  | .C_SRLI (i, .Cregidx rd) => .SHIFTIOP (i, expanded rd, expanded rd, .SRLI)
  | .C_SLLI (i, rd) => .SHIFTIOP (i, rd, rd, .SLLI)
  | .C_BEQZ (i, .Cregidx rs) => .BTYPE ((i ++ 0#1).signExtend 13, r 0, expanded rs, .BEQ)
  | .C_BNEZ (i, .Cregidx rs) => .BTYPE ((i ++ 0#1).signExtend 13, r 0, expanded rs, .BNE)
  | .C_J i => .JAL ((i ++ 0#1).signExtend 21, r 0)
  | .C_JR rs => .JALR (0, rs, r 0)
  | .C_LD (i, .Cregidx rs, .Cregidx rd) =>
    .LOAD (i.zeroExtend 12 <<< 3, expanded rs, expanded rd, false, 8)
  | .C_SD (i, .Cregidx rs, .Cregidx rd) =>
    .STORE (i.zeroExtend 12 <<< 3, expanded rd, expanded rs, 8)
  | .C_LDSP (i, rd) => .LOAD (i.zeroExtend 12 <<< 3, r 2, rd, false, 8)
  | .C_SDSP (i, rd) => .STORE (i.zeroExtend 12 <<< 3, rd, r 2, 8)
  | i => i

def execute (i : instruction) : SailM ExecutionResult :=
  match scalar i with
  | .ITYPE (imm, rs, rd, op) => execute_ITYPE imm rs rd op
  | .RTYPE (rs2, rs1, rd, op) => execute_RTYPE rs2 rs1 rd op
  | .SHIFTIOP (imm, rs, rd, op) => execute_SHIFTIOP imm rs rd op
  | .UTYPE (imm, rd, .LUI) => execute_UTYPE imm rd .LUI
  | .LOAD (imm, rs, rd, false, 8) => execute_LOAD imm rs rd false 8
  | .STORE (imm, rs, rd, 8) => execute_STORE imm rs rd 8
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .JAL (imm, rd) => execute_JAL imm rd
  | .JALR (imm, rs, rd) => execute_JALR imm rs rd
  | _ => pure (.Illegal_Instruction ())

/-- Access sites are based on pre-retirement register values. The map is
kept separate from the fetch/decode path and must agree with it. -/
def dataAccess : Nat → Option (Bool × Register × Word)
  | 2 => some (true, .x2, 0)
  | 4 => some (true, .x2, 8)
  | 6 => some (true, .x2, 16)
  | 8 => some (true, .x2, 24)
  | 10 => some (true, .x2, 32)
  | 12 => some (true, .x2, 40)
  | 14 => some (true, .x2, 48)
  | 16 => some (true, .x2, 56)
  | 18 => some (true, .x2, 64)
  | 20 => some (true, .x2, 72)
  | 22 => some (true, .x2, 80)
  | 24 => some (true, .x2, 88)
  | 26 => some (true, .x2, 96)
  | 30 => some (false, .x11, 0)
  | 34 => some (false, .x11, 8)
  | 46 => some (true, .x2, 128)
  | 56 => some (false, .x2, 136)
  | 64 => some (true, .x19, 56)
  | 68 => some (false, .x19, 16)
  | 82 => some (false, .x31, 209)
  | 90 => some (false, .x31, 225)
  | 124 => some (false, .x25, 208)
  | 142 => some (true, .x2, 160)
  | 144 => some (true, .x2, 168)
  | 146 => some (true, .x2, 176)
  | 152 => some (false, .x31, 169)
  | 164 => some (false, .x31, 153)
  | 172 => some (false, .x31, 145)
  | 182 => some (false, .x5, 16)
  | 186 => some (false, .x5, 0)
  | 192 => some (true, .x2, 144)
  | 194 => some (true, .x2, 152)
  | 200 => some (false, .x31, 169)
  | 210 => some (true, .x2, 112)
  | 222 => some (false, .x2, 120)
  | 228 => some (false, .x10, 16)
  | 256 => some (false, .x10, 0)
  | 264 => some (false, .x10, 8)
  | 296 => some (false, .x19, 56)
  | 304 => some (true, .x19, 56)
  | 340 => some (false, .x31, 241)
  | 348 => some (false, .x2, 144)
  | 350 => some (false, .x2, 152)
  | 358 => some (false, .x5, 8)
  | 366 => some (false, .x5, 16)
  | 386 => some (true, .x2, 144)
  | 388 => some (true, .x2, 152)
  | 390 => some (false, .x2, 160)
  | 400 => some (false, .x2, 168)
  | 408 => some (true, .x2, 160)
  | 410 => some (true, .x2, 168)
  | 416 => some (false, .x2, 176)
  | 422 => some (true, .x2, 176)
  | 436 => some (true, .x2, 112)
  | 450 => some (false, .x2, 176)
  | 470 => some (false, .x2, 0)
  | 472 => some (false, .x2, 8)
  | 474 => some (false, .x2, 16)
  | 476 => some (false, .x2, 24)
  | 478 => some (false, .x2, 32)
  | 480 => some (false, .x2, 40)
  | 482 => some (false, .x2, 48)
  | 484 => some (false, .x2, 56)
  | 486 => some (false, .x2, 64)
  | 488 => some (false, .x2, 72)
  | 490 => some (false, .x2, 80)
  | 492 => some (false, .x2, 88)
  | 494 => some (false, .x2, 96)
  | _ => none

def observe (base : Word) (s : RAMMachine) : Option (List MachineEvent) := do
  let pc ← s.regs.get? .PC
  let offset := (pc - base).toNat
  if offset ∉ offsets then none else
  let instrFetch :=
    if pc.toNat % 4 = 0 then [MachineEvent.fetch pc 4]
    else .fetch pc 2 :: if width offset = 4 then [.fetch (pc + 2) 2] else []
  match dataAccess offset with
  | none => return instrFetch
  | some (write, reg, disp) =>
    match reg with
    | .x2 =>
      let addr := (← s.regs.get? .x2) + disp
      return instrFetch ++ [if write then .write addr 8 else .read addr 8]
    | .x5 =>
      let addr := (← s.regs.get? .x5) + disp
      return instrFetch ++ [if write then .write addr 8 else .read addr 8]
    | .x10 =>
      let addr := (← s.regs.get? .x10) + disp
      return instrFetch ++ [if write then .write addr 8 else .read addr 8]
    | .x11 =>
      let addr := (← s.regs.get? .x11) + disp
      return instrFetch ++ [if write then .write addr 8 else .read addr 8]
    | .x19 =>
      let addr := (← s.regs.get? .x19) + disp
      return instrFetch ++ [if write then .write addr 8 else .read addr 8]
    | .x25 =>
      let addr := (← s.regs.get? .x25) + disp
      return instrFetch ++ [if write then .write addr 8 else .read addr 8]
    | .x31 =>
      let addr := (← s.regs.get? .x31) + disp
      return instrFetch ++ [if write then .write addr 8 else .read addr 8]
    | _ => none

inductive Fetched (base : Word) : RAMMachine → List MachineEvent → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched base s [] s
  | next {s t u : RAMMachine} {head tail : List MachineEvent}
      (observation : observe base s = some head)
      (step : (retireFetched execute).run s = .ok true t)
      (rest : Fetched base t tail u) :
      Fetched base s (head ++ tail) u

end Quic.DetectLoss.RISCV64
