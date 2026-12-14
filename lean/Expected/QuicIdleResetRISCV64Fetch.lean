import Expected.QuicIdleResetRISCV64
import Models.RISCV64WordRAM
import Requirements.QuicPTOPeriodUncapped

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event)

abbrev Word := BitVec 64

def address (base : Word) (off : Nat) : Word := base + BitVec.ofNat 64 off

def execute : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .UTYPE (imm, dst, .LUI) => execute_UTYPE imm dst .LUI
  | .SHIFTIOP (imm, src, dst, .SLLI) => execute_SHIFTIOP imm src dst .SLLI
  | .RTYPE (rhs, lhs, dst, .ADD) => execute_RTYPE rhs lhs dst .ADD
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .LOAD (imm, src, dst, false, 8) => execute_LOAD imm src dst false 8
  | .STORE (imm, src, dst, 8) => execute_STORE imm src dst 8
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def regAddress (s : RAMMachine) (src : regidx) (imm : BitVec 12) : Option Word :=
  match (rX_bits src).run s with
  | .ok value _ => some (value + imm.signExtend 64)
  | _ => none

def observe (s : RAMMachine) (inst : instruction) : Option Event := do
  let pc ← s.regs.get? .PC
  match inst with
  | .LOAD (imm, src, _, false, 8) => return (pc, some (← regAddress s src imm,8), none)
  | .STORE (imm, _, src, 8) => return (pc, none, some (← regAddress s src imm,8))
  | _ => return (pc, none, none)

inductive Fetched : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : Fetched s [] s
  | next {s q t : RAMMachine} {inst : instruction} {event : Event} {events : List Event}
      (decoded : ∃ word, (fetch ()).run s = .ok (.F_Base word) s ∧
        (encdec_backwards word).run s = .ok inst s)
      (obs : observe s inst = some event)
      (step : (retireFetched execute).run s = .ok true q)
      (tail : Fetched q events t) : Fetched s (event::events) t

def lowHalf (word : BitVec 32) : BitVec 16 := BitVec.extractLsb' 0 16 word
def highHalf (word : BitVec 32) : BitVec 16 := BitVec.extractLsb' 16 16 word

def FetchExpected : Prop :=
  ∀ map s after base j row dest event, words[j]? = some row →
    s.regs.get? .PC = some (address base (4 * j)) →
    Sail.BitVec.access (address base (4 * j)) 0 = 0#1 →
    InitialFetchGranules map s (address base (4 * j)) (lowHalf row.1) (highHalf row.1) →
    (currentlyEnabled .Ext_Zca).run s = .ok true s → DecodeFeatures s →
    observe s row.2 = some event →
    (execute row.2).run (put s .nextPC (address base (4 * j + 4))) = .ok (.Retire_Success ()) after →
    after.regs.get? .nextPC = some dest →
    Fetched s [event] (put after .PC dest)

end Quic.IdleReset.RISCV64
