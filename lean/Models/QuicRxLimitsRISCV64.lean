import Models.RISCV64WordRAM
import Expected.QuicRxLimitsBaseline

noncomputable section
namespace Quic.RxLimits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

open Baseline

def fetchBytes : List (BitVec 8) :=
  [0x18, 0x62, 0x93, 0x52, 0xe7, 0x03, 0x63, 0x9d, 0x02, 0x04, 0x1c, 0x66,
   0x03, 0x38, 0x85, 0x14, 0x63, 0x6a, 0xe8, 0x04, 0x83, 0x38, 0x05, 0x14,
   0x81, 0xcb, 0xfd, 0x52, 0x63, 0x04, 0x58, 0x00, 0x63, 0x12, 0x07, 0x05,
   0x63, 0x60, 0x17, 0x05, 0x83, 0x32, 0x05, 0x15, 0x63, 0xea, 0xe2, 0x02,
   0x63, 0xf3, 0xe8, 0x02, 0xb3, 0x02, 0x17, 0x41, 0x13, 0x83, 0xf5, 0x7f,
   0x83, 0x33, 0x93, 0x05, 0x9e, 0x92, 0x63, 0xef, 0x72, 0x00, 0x83, 0x33,
   0x13, 0x05, 0x63, 0xeb, 0x53, 0x00, 0x23, 0x30, 0xe5, 0x14, 0xa3, 0x3c,
   0x53, 0x04, 0x81, 0x42, 0x99, 0xc7, 0x23, 0x34, 0xe5, 0x14, 0x21, 0xa0,
   0x8d, 0x42, 0x11, 0xa0, 0x99, 0x42, 0x23, 0xb0, 0x56, 0x00, 0x01, 0x45,
   0x82, 0x80, 0x01, 0x00]

def bodyLength : Nat := 110

def image : List UInt8 := fetchBytes.map UInt8.ofBitVec

def sites : List Nat := [0, 2, 6, 10, 12, 16, 20, 24, 26, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 66, 70, 74, 78, 82, 86, 88, 90, 94, 96, 98, 100, 102, 106, 108]

def halfword (offset : Nat) : BitVec 16 :=
  fetchBytes[offset + 1]! ++ fetchBytes[offset]!

abbrev r : BitVec 5 → regidx := .Regidx

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_BEQZ (imm, src) => execute_C_BEQZ imm src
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

end Quic.RxLimits.RISCV64
