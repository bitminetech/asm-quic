import Models.RISCV64WordRAM
import Expected.QuicStreamCreditBaseline

noncomputable section
namespace Quic.StreamCredit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

open Baseline

def fetchBytes : List (BitVec 8) :=
  [0xfd, 0x58, 0x93, 0xd6, 0x28, 0x00, 0x83, 0x32, 0x06, 0x03, 0x13, 0xf3,
   0x02, 0x10, 0x63, 0x1f, 0x03, 0x02, 0x03, 0x33, 0x86, 0x14, 0x63, 0x1b,
   0x13, 0x03, 0x03, 0x33, 0x05, 0x07, 0x83, 0x33, 0x86, 0x13, 0x03, 0x37,
   0x06, 0x15, 0xb3, 0x07, 0x77, 0x40, 0x13, 0x58, 0x13, 0x00, 0x63, 0x6f,
   0xf8, 0x00, 0x9a, 0x93, 0x63, 0xf3, 0x76, 0x00, 0xb6, 0x83, 0x63, 0x79,
   0x77, 0x00, 0x23, 0x38, 0x76, 0x14, 0x85, 0x68, 0xb3, 0xe2, 0x12, 0x01,
   0x23, 0x38, 0x56, 0x02, 0x03, 0x33, 0x85, 0x06, 0x93, 0x88, 0x85, 0x7f,
   0x83, 0xb3, 0x88, 0x06, 0x03, 0xb7, 0x88, 0x05, 0xb3, 0x07, 0x77, 0x40,
   0x13, 0x58, 0x13, 0x00, 0x63, 0x60, 0xf8, 0x02, 0x9a, 0x93, 0x63, 0xf3,
   0x76, 0x00, 0xb6, 0x83, 0x63, 0x7a, 0x77, 0x00, 0x23, 0xbc, 0x78, 0x04,
   0x83, 0xb2, 0x85, 0x04, 0x93, 0xe2, 0x02, 0x08, 0x23, 0xb4, 0x55, 0x04,
   0x01, 0x45, 0x82, 0x80, 0x13, 0x00]

def bodyLength : Nat := 136

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 2, 6, 10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50, 52, 56, 58, 62, 66, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 106, 110, 112, 116, 120, 124, 128, 132, 134]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
    | .C_MV (rhs, dst) => execute_C_MV rhs dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_ADD (rhs, dst) => execute_C_ADD rhs dst
    | .C_J off => execute_C_J off
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

def decodeAt (offset : Nat) : SailM (Nat × instruction) := do
  let low := halfword offset
  if isRVC low then
    return (2, expand (← encdec_compressed_backwards low))
  else
    return (4, ← encdec_backwards (halfword (offset + 2) ++ low))

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_Base word => return some (4, ← encdec_backwards word)
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | _ => return none

def scalar : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, dataWidth) => execute_STORE imm src dst dataWidth
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (offset, rhs, lhs, op) => execute_BTYPE offset rhs lhs op
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .JAL (offset, dst) => execute_JAL offset dst
  | .JALR (offset, src, dst) => execute_JALR offset src dst
  | _ => pure (.Illegal_Instruction ())

/-- Data observations are taken from the decoded instruction's register operands. -/
def observed (width : Nat) (inst : instruction) : SailM Access := do
  let pc ← get_arch_pc ()
  match inst with
  | .LOAD (imm, src, _, _, dataWidth) =>
    let ptr ← rX_bits src
    return ⟨pc, width, some (ptr + sign_extend (m := 64) imm, dataWidth), none⟩
  | .STORE (imm, _, dst, dataWidth) =>
    let ptr ← rX_bits dst
    return ⟨pc, width, none, some (ptr + sign_extend (m := 64) imm, dataWidth)⟩
  | _ => return ⟨pc, width, none, none⟩

def fetchedStep : SailM (Option Access) := do
  match ← fetchDecode with
  | some (width, inst) =>
    let event ← observed (if (← get_arch_pc ()).toNat % 4 = 0 then 4 else width) inst
    if ← retireDecoded scalar width inst then return some event else return none
  | none => return none

inductive Executes : List Access → RAMMachine → RAMMachine → Prop where
  | stop (s : RAMMachine) : Executes [] s s
  | next {events : List Access} {s t u : RAMMachine} {e : Access}
      (atPC : s.regs.get? .PC = some e.pc)
      (step : fetchedStep.run s = .ok (some e) t)
      (tail : Executes events t u) :
      Executes (e :: events) s u

end Quic.StreamCredit.RISCV64
