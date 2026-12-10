import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Vlen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Linked leaf bytes, including the compressed instructions. -/
def imageBytes : List (BitVec 8) :=
  [0x83,0x32,0x05,0x00,0x13,0x03,0x00,0x04,0x63,0xeb,0x62,0x00,0x11,0x63,0x63,0xea,
   0x62,0x00,0x37,0x03,0x00,0x40,0x63,0xe8,0x62,0x00,0xa1,0x42,0x31,0xa0,0x85,0x42,
   0x21,0xa0,0x89,0x42,0x11,0xa0,0x91,0x42,0x23,0xb0,0x55,0x00,0x01,0x45,0x82,0x80]

def sites : List Nat := [0,4,8,12,14,18,22,26,28,30,32,34,36,38,40,44,46]

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

private abbrev r : BitVec 5 → regidx := .Regidx

/-- Dispatch the site's scalar instructions to the generated Sail handlers.
    Compressed expansions are the ones specified by Sail's ExecuteAs result. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (0, .Regidx 10, .Regidx 5, false, 8) => execute_LOAD 0 (r 10) (r 5) false 8
  | .ITYPE (64, .Regidx 0, .Regidx 6, .ADDI) => execute_ITYPE 64 (r 0) (r 6) .ADDI
  | .BTYPE (offset, .Regidx 6, .Regidx 5, .BLTU) =>
      if offset = 22 ∨ offset = 20 ∨ offset = 16 then execute_BTYPE offset (r 6) (r 5) .BLTU
      else pure (.Illegal_Instruction ())
  | .C_LUI (4, .Regidx 6) => execute_UTYPE 4 (r 6) .LUI
  | .UTYPE (262144, .Regidx 6, .LUI) => execute_UTYPE 262144 (r 6) .LUI
  | .C_LI (imm, .Regidx rd) =>
      if rd = 5 ∧ (imm = 1 ∨ imm = 2 ∨ imm = 4 ∨ imm = 8) ∨ rd = 10 ∧ imm = 0 then
        execute_ITYPE (sign_extend (m := 12) imm) (r 0) (r rd) .ADDI
      else pure (.Illegal_Instruction ())
  | .C_J imm =>
      if imm = 2 ∨ imm = 4 ∨ imm = 6 then
        execute_JAL (sign_extend (m := 21) (imm +++ 0#1)) (r 0)
      else pure (.Illegal_Instruction ())
  | .STORE (0, .Regidx 5, .Regidx 11, 8) => execute_STORE 0 (r 5) (r 11) 8
  | .C_JR (.Regidx 1) => execute_JALR 0 (r 1) (r 0)
  | _ => pure (.Illegal_Instruction ())

/-- Each PC is sampled from the actual machine before a successful fetched step. -/
def run : Nat → SailM (Option (List Address))
  | 0 => pure (some [])
  | n + 1 => do
      let pc ← get_arch_pc ()
      let retired ← retireFetched executeSite
      if retired then
        let rest ← run n
        pure (rest.map (pc :: ·))
      else pure none

end Quic.Vlen.RISCV64
