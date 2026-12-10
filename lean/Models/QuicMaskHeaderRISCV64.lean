import Models.RISCV64WordRAM

noncomputable section
namespace Quic.MaskHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Linked RV64GC bytes, excluding tail padding. -/
def bytes : List UInt8 :=
  [0x83, 0x32, 0x05, 0x00, 0x03, 0xb3, 0x05, 0x00, 0x0e, 0x03, 0x85, 0x43,
   0xb3, 0x93, 0x63, 0x00, 0xfd, 0x13, 0xa2, 0x03, 0x13, 0xde, 0x32, 0x00,
   0x13, 0x7e, 0x0e, 0x01, 0x13, 0x4e, 0xfe, 0x01, 0xb3, 0xe3, 0xc3, 0x01,
   0x03, 0x33, 0x06, 0x00, 0xb3, 0xf3, 0x63, 0x00, 0xb3, 0xc2, 0x72, 0x00,
   0x23, 0x30, 0x55, 0x00, 0x01, 0x45, 0x82, 0x80]

private abbrev r : BitVec 5 → regidx := .Regidx
inductive Encoding where
  | short (half : BitVec 16)
  | long (word : BitVec 32)

def Encoding.bytes : Encoding → List UInt8
  | .short w => [UInt8.ofNat w.toNat, UInt8.ofNat (w >>> (8 : Nat)).toNat]
  | .long w => [UInt8.ofNat w.toNat, UInt8.ofNat (w >>> (8 : Nat)).toNat,
      UInt8.ofNat (w >>> (16 : Nat)).toNat, UInt8.ofNat (w >>> (24 : Nat)).toNat]

def decodedSites : List (Nat × Encoding × instruction) :=
  [(0, .long 0x00053283, .LOAD (0, r 10, r 5, false, 8)),
   (4, .long 0x0005b303, .LOAD (0, r 11, r 6, false, 8)),
   (8, .short 0x030e, .C_SLLI (3, r 6)),
   (10, .short 0x4385, .C_LI (1, r 7)),
   (12, .long 0x006393b3, .RTYPE (r 6, r 7, r 7, .SLL)),
   (16, .short 0x13fd, .C_ADDI (-1, r 7)),
   (18, .short 0x03a2, .C_SLLI (8, r 7)),
   (20, .long 0x0032de13, .SHIFTIOP (3, r 5, r 28, .SRLI)),
   (24, .long 0x010e7e13, .ITYPE (16, r 28, r 28, .ANDI)),
   (28, .long 0x01fe4e13, .ITYPE (31, r 28, r 28, .XORI)),
   (32, .long 0x01c3e3b3, .RTYPE (r 28, r 7, r 7, .OR)),
   (36, .long 0x00063303, .LOAD (0, r 12, r 6, false, 8)),
   (40, .long 0x0063f3b3, .RTYPE (r 6, r 7, r 7, .AND)),
   (44, .long 0x0072c2b3, .RTYPE (r 7, r 5, r 5, .XOR)),
   (48, .long 0x00553023, .STORE (0, r 5, r 10, 8)),
   (52, .short 0x4501, .C_LI (0, r 10)),
   (54, .short 0x8082, .C_JR (r 1))]

/-- The base and compressed instruction cases reached by the linked leaf. -/
def executeSite : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, false, 8) => execute_LOAD imm src dst false 8
  | .C_ADDI (imm, rd) => execute_ITYPE (imm.signExtend 12) rd rd .ADDI
  | .C_LI (imm, rd) => execute_ITYPE (imm.signExtend 12) (r 0) rd .ADDI
  | .C_SLLI (count, rd) => execute_SHIFTIOP count rd rd .SLLI
  | .C_JR src => execute_JALR 0 src (r 0)
  | .ITYPE (imm, src, dst, .ANDI) => execute_ITYPE imm src dst .ANDI
  | .ITYPE (imm, src, dst, .XORI) => execute_ITYPE imm src dst .XORI
  | .RTYPE (rs2, rs1, dst, .SLL) => execute_RTYPE rs2 rs1 dst .SLL
  | .RTYPE (rs2, rs1, dst, .OR) => execute_RTYPE rs2 rs1 dst .OR
  | .RTYPE (rs2, rs1, dst, .XOR) => execute_RTYPE rs2 rs1 dst .XOR
  | .RTYPE (rs2, rs1, dst, .AND) => execute_RTYPE rs2 rs1 dst .AND
  | .SHIFTIOP (imm, src, dst, .SRLI) => execute_SHIFTIOP imm src dst .SRLI
  | .STORE (imm, src, dst, 8) => execute_STORE imm src dst 8
  | _ => pure (.Illegal_Instruction ())

abbrev Access := Address × Nat
abbrev Event := Address × Option Access × Option Access

/-- Observe the address consumed by each reached memory-form instruction. -/
def observe (pc : Address) (op : instruction) : SailM Event := do
  match op with
  | .LOAD (0, src, _, false, 8) =>
      let address ← rX_bits src
      pure (pc, some (address, 8), none)
  | .STORE (0, _, dst, 8) =>
      let address ← rX_bits dst
      pure (pc, none, some (address, 8))
  | _ => pure (pc, none, none)

/-- Pin observation to the real fetched decoder and the designated Sail handlers. -/
def retireObserved : SailM (Option Event) := do
  let pc ← get_arch_pc ()
  match ← fetch () with
  | .F_RVC word =>
      let i ← encdec_compressed_backwards word
      let event ← observe pc i
      let retired ← retireDecoded executeSite 2 i
      pure (if retired then some event else none)
  | .F_Base word =>
      let i ← encdec_backwards word
      let event ← observe pc i
      let retired ← retireDecoded executeSite 4 i
      pure (if retired then some event else none)
  | _ => pure none

def run : Nat → SailM (Option (List Event))
  | 0 => pure (some [])
  | n + 1 => do
      match ← retireObserved with
      | none => pure none
      | some event =>
          let rest ← run n
          pure (rest.map (event :: ·))

def sites : List Nat := decodedSites.map (fun (offset, _, _) => offset)

def halfword (offset : Nat) : BitVec 16 :=
  bytes[offset + 1]!.toBitVec ++ bytes[offset]!.toBitVec

end Quic.MaskHeader.RISCV64
