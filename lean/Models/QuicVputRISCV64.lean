import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Vput.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def imageBytes : List (BitVec 8) :=
  [0x14, 0x61, 0x05, 0x47, 0x93, 0x07, 0x00, 0x04, 0x63, 0xe4, 0xf6, 0x02,
   0x09, 0x47, 0x91, 0x67, 0x63, 0xee, 0xf6, 0x00, 0x11, 0x47, 0xb7, 0x07,
   0x00, 0x40, 0x63, 0xe6, 0xf6, 0x00, 0x21, 0x47, 0x8d, 0x47, 0xfa, 0x17,
   0x29, 0xa0, 0x85, 0x47, 0xfe, 0x07, 0x11, 0xa0, 0x91, 0x67, 0xdd, 0x8e,
   0x9c, 0x61, 0x63, 0xee, 0xe7, 0x00, 0x18, 0xe2, 0x93, 0x07, 0x86, 0x00,
   0xba, 0x97, 0xfd, 0x17, 0x23, 0x80, 0xd7, 0x00, 0xa1, 0x82, 0x7d, 0x17,
   0x7d, 0xfb, 0x01, 0x45, 0x82, 0x80, 0x05, 0x45, 0x82, 0x80]

def sites : List Nat :=
  [0,2,4,8,12,14,16,20,22,26,30,32,34,36,38,40,42,44,46,48,50,54,56,
   60,62,64,68,70,72,74,76,78,80]

def halfword (offset : Nat) : BitVec 16 :=
  imageBytes[offset + 1]! ++ imageBytes[offset]!

private abbrev r : BitVec 5 → regidx := .Regidx

/-- The generated Sail expansions of the compressed forms reached in this leaf. -/
def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_LD (imm, src, dst) => execute_C_LD imm src dst
    | .C_SD (imm, src, dst) => execute_C_SD imm src dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI (imm, dst) => execute_C_ADDI imm dst
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_SRLI (imm, dst) => execute_C_SRLI imm dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_OR (dst, src) => execute_C_OR dst src
    | .C_ADD (dst, src) => execute_C_ADD dst src
    | .C_J offset => execute_C_J offset
    | .C_BNEZ (offset, src) => execute_C_BNEZ offset src
    | .C_JR src => execute_C_JR src
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs expanded => expanded
  | _ => inst

/-- Dispatch the scalar instruction families in the frozen image. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .UTYPE (imm, dst, .LUI) => execute_UTYPE imm dst .LUI
  | .BTYPE (offset, rhs, lhs, .BLTU) => execute_BTYPE offset rhs lhs .BLTU
  | .BTYPE (offset, rhs, lhs, .BNE) => execute_BTYPE offset rhs lhs .BNE
  | .SHIFTIOP (imm, src, dst, .SRLI) => execute_SHIFTIOP imm src dst .SRLI
  | .SHIFTIOP (imm, src, dst, .SLLI) => execute_SHIFTIOP imm src dst .SLLI
  | .RTYPE (rhs, lhs, dst, .OR) => execute_RTYPE rhs lhs dst .OR
  | .RTYPE (rhs, lhs, dst, .ADD) => execute_RTYPE rhs lhs dst .ADD
  | .JAL (offset, dst) => execute_JAL offset dst
  | .JALR (offset, src, dst) => execute_JALR offset src dst
  | _ => pure (.Illegal_Instruction ())

inductive Observation where
  | fetch (address : Address)
  | read (address : Address) (size : Nat)
  | write (address : Address) (size : Nat)
  | returnTo (address : Address)
  deriving DecidableEq

def observe (inst : instruction) : SailM (List Observation) := do
  let pc ← get_arch_pc ()
  let data ← match inst with
    | .LOAD (imm, src, _, _, size) => do
      let base ← rX_bits src
      pure [.read (base + sign_extend (m := 64) imm) size]
    | .STORE (imm, _, dst, size) => do
      let base ← rX_bits dst
      pure [.write (base + sign_extend (m := 64) imm) size]
    | .JALR (0, .Regidx 1, .Regidx 0) => do
      let target ← rX_bits (r 1)
      pure [.returnTo (target &&& (~~~1#64))]
    | _ => pure []
  pure (.fetch pc :: data)

def step (width : Nat) (decoded : instruction) : SailM (Option (List Observation)) := do
  let inst := expand decoded
  let trace ← observe inst
  if ← retireDecoded executeSite width inst then pure (some trace) else pure none

def run : Nat → SailM (Option (List Observation))
  | 0 => pure (some [])
  | n + 1 => do
      let retired ← match ← fetch () with
        | .F_RVC word => step 2 (← encdec_compressed_backwards word)
        | .F_Base word => step 4 (← encdec_backwards word)
        | _ => pure none
      match retired with
      | none => pure none
      | some trace =>
        let rest ← run n
        pure (rest.map (trace ++ ·))

end Quic.Vput.RISCV64
